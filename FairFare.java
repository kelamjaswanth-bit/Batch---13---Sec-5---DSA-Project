import java.io.*;
import java.util.*;

/**
 * FAIR FARE - Ride-sharing demand and surge analysis (Team 13)
 * ONE FILE with everything.
 *
 * Run:   javac FairFare.java
 *        java FairFare --show-input     (shows the INPUT: requests + drivers, writes requests.csv)
 *        java FairFare --window 4       (demand, surge, hot regions)       -> slide 10 left
 *        java FairFare --bench          (hashing, memoisation, backtracking) -> slide 10 right
 */
public class FairFare {

    // ======================= INPUT: simulated ride requests =======================
    /** Simulated ride requests for a 5 x 5 city grid (25 zones) over 60 minutes (12 five-minute windows). */
    static class Sim {
        static final int ROWS = 5, COLS = 5, Z = ROWS * COLS, W = 12, WINDOW_MIN = 5;
        static final double CAP = 2.5;

        final int[] zone, minute;   // request i happened in zone[i] at minute[i]
        final int[] drivers = new int[Z];

        Sim(int n, long seed) {
            Random rnd = new Random(seed);
            zone = new int[n];
            minute = new int[n];
            // Hot zones (0-based): Z06, Z07, Z11, Z12, Z13 get extra demand at minutes 20-24
            Set<Integer> hot = Set.of(5, 6, 10, 11, 12);
            for (int z = 0; z < Z; z++) drivers[z] = hot.contains(z) ? 15 + rnd.nextInt(12) : 18 + rnd.nextInt(14);
            for (int i = 0; i < n; i++) {
                int t = rnd.nextInt(60), z;
                if (t >= 20 && t < 25 && rnd.nextInt(100) < 55) {
                    Integer[] h = hot.toArray(new Integer[0]);
                    Arrays.sort(h);
                    z = h[rnd.nextInt(h.length)];
                } else z = rnd.nextInt(Z);
                zone[i] = z;
                minute[i] = t;
            }
        }

        int n() { return zone.length; }

        /** Surge = demand / drivers scaled, never below 1.0 and never above the 2.5x cap. */
        static double surge(int demand, int drv) {
            double raw = 0.6 * demand / Math.max(1, drv);
            return Math.min(CAP, Math.max(1.0, Math.round(raw * 10) / 10.0));
        }
    }

    // ======================= COUNTING (CO1): brute force vs hash map =======================
    static class Counting {
        /** Brute force: every (zone, window) cell rescans all N requests.  Time O(Z*W*N), space O(Z*W) result. */
        static int[][] brute(Sim s) {
            int[][] c = new int[Sim.Z][Sim.W];
            for (int z = 0; z < Sim.Z; z++)
                for (int w = 0; w < Sim.W; w++)
                    for (int i = 0; i < s.n(); i++)
                        if (s.zone[i] == z && s.minute[i] / Sim.WINDOW_MIN == w) c[z][w]++;
            return c;
        }

        /** Hash map: one pass over the requests.  Time O(N), space O(Z*W). */
        static Map<Integer, Integer> hash(Sim s) {
            Map<Integer, Integer> counts = new HashMap<>();
            for (int i = 0; i < s.n(); i++)
                counts.merge(s.zone[i] * Sim.W + s.minute[i] / Sim.WINDOW_MIN, 1, Integer::sum);
            return counts;
        }
    }

    // ======================= RECURSION (CO2): flood fill, backtracking, memoisation =======================
    static class Recursion {
        // ---------- recursive flood fill on the 5 x 5 zone grid ----------
        static int maxDepth;

        static int fill(boolean[][] hot, boolean[][] seen, int r, int c, int depth) {
            if (r < 0 || c < 0 || r >= Sim.ROWS || c >= Sim.COLS || !hot[r][c] || seen[r][c]) return 0; // base case
            seen[r][c] = true;
            maxDepth = Math.max(maxDepth, depth);
            return 1 + fill(hot, seen, r + 1, c, depth + 1) + fill(hot, seen, r - 1, c, depth + 1)
                     + fill(hot, seen, r, c + 1, depth + 1) + fill(hot, seen, r, c - 1, depth + 1);
        }

        // ---------- backtracking: choose k zones that cover the most requests ----------
        static long calls;
        static int bestSum;
        static List<Integer> bestPick = new ArrayList<>();

        /** Two zones are neighbours if they touch on the 5 x 5 grid. */
        static boolean adjacent(int a, int b) {
            return Math.abs(a / Sim.COLS - b / Sim.COLS) + Math.abs(a % Sim.COLS - b % Sim.COLS) == 1;
        }

        static boolean safe(List<Integer> chosen, int z) {
            for (int c : chosen) if (adjacent(c, z)) return false;
            return true;
        }

        /** Include / skip each zone; undo after trying; prune when the choice is impossible. */
        static void pick(int[] demand, int[] order, int idx, int k, List<Integer> chosen, int sum) {
            calls++;
            if (chosen.size() == k) {                       // base case: k zones chosen
                if (sum > bestSum) { bestSum = sum; bestPick = new ArrayList<>(chosen); }
                return;
            }
            if (idx == order.length) return;                // base case: no zones left
            if (order.length - idx < k - chosen.size()) return;   // prune: not enough zones left
            int z = order[idx];
            if (safe(chosen, z)) {                          // prune: no two chosen zones may touch
                chosen.add(z);                              // include
                pick(demand, order, idx + 1, k, chosen, sum + demand[z]);
                chosen.remove(chosen.size() - 1);           // undo
            }
            pick(demand, order, idx + 1, k, chosen, sum);   // skip
        }

        // ---------- surge smoothing: s(t) = 0.5*raw(t) + 0.3*s(t-1) + 0.2*s(t-2) ----------
        static long naiveCalls, memoCalls;

        static double naive(double[] raw, int t) {
            naiveCalls++;
            if (t <= 1) return raw[t];
            return 0.5 * raw[t] + 0.3 * naive(raw, t - 1) + 0.2 * naive(raw, t - 2);
        }

        static double memo(double[] raw, int t, Map<Integer, Double> cache) {
            memoCalls++;
            if (t <= 1) return raw[t];
            Double hit = cache.get(t);
            if (hit != null) return hit;
            double v = 0.5 * raw[t] + 0.3 * memo(raw, t - 1, cache) + 0.2 * memo(raw, t - 2, cache);
            cache.put(t, v);
            return v;
        }

        static double iterative(double[] raw, int t) {
            double a = raw[0], b = raw[1];
            if (t == 0) return a;
            for (int i = 2; i <= t; i++) { double c = 0.5 * raw[i] + 0.3 * b + 0.2 * a; a = b; b = c; }
            return b;
        }
    }

    // ======================= MAIN =======================
    public static void main(String[] args) throws IOException {
        String mode = args.length > 0 ? args[0] : "--window";
        if (mode.equals("--show-input")) showInput();
        else if (mode.equals("--bench")) benchmark();
        else demand(args);
    }

    /** Shows the INPUT the program works on and saves it as requests.csv */
    static void showInput() throws IOException {
        Sim s = new Sim(6000, 42);
        System.out.println("INPUT 1: ride requests (zone, minute)  - " + s.n() + " requests, seed 42");
        System.out.println("request#  zone  minute");
        for (int i = 0; i < 8; i++) System.out.printf("%8d  Z%02d   %5d%n", i + 1, s.zone[i] + 1, s.minute[i]);
        System.out.println("   ...");
        System.out.println("INPUT 2: drivers available in each zone (5 x 5 grid)");
        for (int r = 0; r < Sim.ROWS; r++) {
            StringBuilder b = new StringBuilder();
            for (int c = 0; c < Sim.COLS; c++) b.append(String.format("Z%02d=%-3d ", r * Sim.COLS + c + 1, s.drivers[r * Sim.COLS + c]));
            System.out.println(b);
        }
        try (PrintWriter w = new PrintWriter("requests.csv")) {
            w.println("request,zone,minute");
            for (int i = 0; i < s.n(); i++) w.println((i + 1) + ",Z" + String.format("%02d", s.zone[i] + 1) + "," + s.minute[i]);
        }
        System.out.println("All requests saved in requests.csv");
    }

    static void demand(String[] args) {
        int window = 4;
        for (int i = 0; i + 1 < args.length; i++) if (args[i].equals("--window")) window = Integer.parseInt(args[i + 1]);
        Sim s = new Sim(6000, 42);
        Map<Integer, Integer> counts = Counting.hash(s);
        System.out.printf("Requests loaded : %,d  | Zones: %d%n", s.n(), Sim.Z);
        System.out.printf("Peak window    : min %d-%d%n", window * 5, window * 5 + 4);

        int[] demand = new int[Sim.Z];
        double[] surge = new double[Sim.Z];
        Integer[] order = new Integer[Sim.Z];
        for (int z = 0; z < Sim.Z; z++) {
            demand[z] = counts.getOrDefault(z * Sim.W + window, 0);
            surge[z] = Sim.surge(demand[z], s.drivers[z]);
            order[z] = z;
        }
        Arrays.sort(order, (a, b) -> Double.compare(surge[b], surge[a]));
        System.out.println("Zone  Demand Drivers Surge");
        for (int k = 0; k < 5; k++) {
            int z = order[k];
            System.out.printf("%-6s%6d%8d x%.1f%n", String.format("Z%02d", z + 1), demand[z], s.drivers[z], surge[z]);
        }
        System.out.printf("Fair cap applied: max x%.1f%n", Sim.CAP);

        boolean[][] hot = new boolean[Sim.ROWS][Sim.COLS], seen = new boolean[Sim.ROWS][Sim.COLS];
        for (int z = 0; z < Sim.Z; z++) hot[z / Sim.COLS][z % Sim.COLS] = surge[z] >= 1.5;
        List<Integer> regions = new ArrayList<>();
        for (int r = 0; r < Sim.ROWS; r++) for (int c = 0; c < Sim.COLS; c++) {
            int size = Recursion.fill(hot, seen, r, c, 1);
            if (size > 0) regions.add(size);
        }
        System.out.println("Hot regions     : " + regions);
        System.out.println("Max stack depth : " + Recursion.maxDepth);
        StringBuilder g = new StringBuilder();
        for (int z = 0; z < Sim.Z; z++) g.append(String.format("%.1f%s", surge[z], z % 5 == 4 ? "\n" : " "));
        System.out.print("GRID\n" + g);
    }

    static double timeMs(Runnable r, int reps) {
        double[] t = new double[reps];
        for (int i = 0; i < reps; i++) { long a = System.nanoTime(); r.run(); t[i] = (System.nanoTime() - a) / 1e6; }
        Arrays.sort(t);
        return t[reps / 2];   // median
    }

    static void benchmark() {
        int[] sizes = {1000, 2000, 4000, 8000, 16000};
        double[] brute = new double[sizes.length], hash = new double[sizes.length];
        volatile_sink = 0;
        for (int w = 0; w < 30; w++) { Sim s = new Sim(16000, 7); volatile_sink += Counting.brute(s)[0][0] + Counting.hash(s).size(); } // JIT warm-up
        for (int k = 0; k < sizes.length; k++) {
            Sim s = new Sim(sizes[k], 7);
            brute[k] = timeMs(() -> volatile_sink += Counting.brute(s)[0][0], 15);
            hash[k] = timeMs(() -> volatile_sink += Counting.hash(s).size(), 15);
            System.out.printf("DATA N=%d brute=%.2f hash=%.2f%n", sizes[k], brute[k], hash[k]);
        }
        int L = sizes.length - 1;
        System.out.printf("N=%d brute      %.2f ms%n", sizes[L], brute[L]);
        System.out.printf("N=%d hash       %.2f ms%n", sizes[L], hash[L]);
        System.out.printf("Speed-up        x%d%n", Math.round(brute[L] / hash[L]));

        System.out.println("--- memoisation, T=30 ---");
        double[] raw = new double[31];
        Random rnd = new Random(3);
        for (int i = 0; i < raw.length; i++) raw[i] = 1.0 + rnd.nextInt(16) / 10.0;
        for (int T : new int[]{10, 20, 25, 30}) {
            Recursion.naiveCalls = 0; Recursion.memoCalls = 0;
            Recursion.naive(raw, T); Recursion.memo(raw, T, new HashMap<>());
            System.out.println("DATA T=" + T + " naive=" + Recursion.naiveCalls + " memo=" + Recursion.memoCalls);
        }
        Recursion.naiveCalls = 0; Recursion.memoCalls = 0;
        double a = Recursion.naive(raw, 30), b = Recursion.memo(raw, 30, new HashMap<>()), c = Recursion.iterative(raw, 30);
        System.out.println("naive calls     " + Recursion.naiveCalls);
        System.out.println("memo  calls     " + Recursion.memoCalls);
        System.out.println("Same answer?    " + (Math.abs(a - b) < 1e-9 && Math.abs(a - c) < 1e-9));

        System.out.println("--- backtracking ---");
        Sim s = new Sim(6000, 42);
        Map<Integer, Integer> counts = Counting.hash(s);
        int[] demand = new int[Sim.Z];
        for (int z = 0; z < Sim.Z; z++) demand[z] = counts.getOrDefault(z * Sim.W + 4, 0);
        Integer[] ord = new Integer[Sim.Z];
        for (int z = 0; z < Sim.Z; z++) ord[z] = z;
        Arrays.sort(ord, (x, y) -> demand[y] - demand[x]);
        int[] top12 = new int[12];
        for (int i = 0; i < 12; i++) top12[i] = ord[i];
        Recursion.calls = 0; Recursion.bestSum = -1;
        Recursion.pick(demand, top12, 0, 3, new ArrayList<>(), 0);
        System.out.println("subsets visited " + Recursion.calls + " (2^12=4096)");
        List<Integer> best = new ArrayList<>();
        for (int z : Recursion.bestPick) best.add(z + 1);
        Collections.sort(best);
        System.out.println("Best 3 zones: " + best + " covers " + Recursion.bestSum);
    }
    
    static volatile long volatile_sink;
}