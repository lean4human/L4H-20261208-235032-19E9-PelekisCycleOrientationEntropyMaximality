import Mathlib.Analysis.SpecialFunctions.Log.Base

/-- The edge indexed by i joins i to its successor modulo n. -/
def PelekisCycleEntropy.cycle (n : ℕ) (i : Fin n) : Finset (Fin n) :=
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  {i, Fin.ofNat n (i.val + 1)}

/-- The number of vertices chosen by at least one edge. -/
def PelekisCycleEntropy.chosenCount {n : ℕ} (orientation : Fin n → Fin n) : ℕ :=
  (Finset.univ.image orientation).card

/-- For n independently oriented two-element edges, each admissible orientation has mass 2⁻ⁿ. -/
noncomputable def PelekisCycleEntropy.entropy {n : ℕ} (edges : Fin n → Finset (Fin n)) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    let p := (((Finset.univ.filter (fun o => ∀ i, o i ∈ edges i)).filter
      (fun o => PelekisCycleEntropy.chosenCount o = k)).card : ℝ) / (2 : ℝ) ^ n;
    -p * Real.logb 2 p

/-- Pelekis's unnumbered cycle maximality conjecture following Theorem 1.5. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ edges : Fin n → Finset (Fin n), (∀ i, (edges i).card = 2) →
      PelekisCycleEntropy.entropy edges ≤ PelekisCycleEntropy.entropy (PelekisCycleEntropy.cycle n)
