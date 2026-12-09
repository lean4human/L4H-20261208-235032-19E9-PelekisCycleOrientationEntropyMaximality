-- trureturing-ref: 28ebd83de70cc263bb273b1f5140cffafc25301c
import Target
import D5.S0.Certificates.Hypergraphs.OrientationEntropyBalance

open D5.S0.Certificates.Hypergraphs.OrientationEntropyBalance (orientations_eq sum_entropy_formula)

-- The three-vertex witness from the TrureTuring degree-balance certificate.
private def witness : Fin 3 → Finset (Fin 3) := ![{0, 1}, {0, 1}, {0, 2}]

private def orientationCount (edges : Fin 3 → Finset (Fin 3)) (k : ℕ) : ℕ :=
  ((Fintype.piFinset edges).filter (fun o => PelekisCycleEntropy.chosenCount o = k)).card

private def countProduct (edges : Fin 3 → Finset (Fin 3)) : ℕ :=
  ∏ k ∈ Finset.range 4, orientationCount edges k ^ orientationCount edges k

private theorem entropy_eq_countProduct (edges : Fin 3 → Finset (Fin 3))
    (hsum : ∑ k ∈ Finset.range 4, orientationCount edges k = 8) :
    PelekisCycleEntropy.entropy edges =
      Real.logb 2 8 - Real.logb 2 (countProduct edges : ℝ) / 8 := by
  simpa only [PelekisCycleEntropy.entropy, orientations_eq, orientationCount, countProduct,
    show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num, Nat.cast_ofNat] using
    sum_entropy_formula (Finset.range 4) (orientationCount edges) 8 (by decide) hsum

theorem pelekisCycleEntropy_counterexample :
    PelekisCycleEntropy.entropy (PelekisCycleEntropy.cycle 3) <
      PelekisCycleEntropy.entropy witness := by
  -- The counts for k = 0, 1, 2, 3 are (0, 1, 5, 2) and (0, 0, 6, 2).
  have witnessTotal : ∑ k ∈ Finset.range 4, orientationCount witness k = 8 := by decide
  have cycleTotal : ∑ k ∈ Finset.range 4, orientationCount (PelekisCycleEntropy.cycle 3) k = 8 := by
    decide
  have witnessProduct : countProduct witness = 12500 := by decide
  have cycleProduct : countProduct (PelekisCycleEntropy.cycle 3) = 186624 := by decide
  rw [entropy_eq_countProduct _ cycleTotal, entropy_eq_countProduct _ witnessTotal,
    cycleProduct, witnessProduct]
  have logLt : Real.logb 2 12500 < Real.logb 2 186624 :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  exact sub_lt_sub_left (div_lt_div_of_pos_right logLt (by norm_num)) _

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro maximal
  have witnessUniform : ∀ i, (witness i).card = 2 := by decide
  exact (not_lt_of_ge (maximal 3 (by decide) witness witnessUniform))
    pelekisCycleEntropy_counterexample
