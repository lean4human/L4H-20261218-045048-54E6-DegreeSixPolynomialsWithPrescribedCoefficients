import Target
import Mathlib

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma DegreeSix.span_bound {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (x : L) (evenRel : x + x ^ 4 + x ^ 16 = 0)
    (oddRel : x ^ 2 + x ^ 8 + x ^ 32 = 0) :
    Module.finrank K
      (Submodule.span K (Set.range fun i : Fin 6 => x ^ (2 ^ i.val))) ≤ 4 := by
  let firstFour (i : Fin 4) := x ^ (2 ^ i.val)
  let small := Submodule.span K (Set.range firstFour)
  have contains (i : Fin 4) : firstFour i ∈ small :=
    Submodule.subset_span ⟨i, rfl⟩
  have h0 : x ∈ small := by simpa [firstFour] using contains 0
  have h1 : x ^ 2 ∈ small := contains 1
  have h2 : x ^ 4 ∈ small := contains 2
  have h3 : x ^ 8 ∈ small := contains 3
  have h4 : x ^ 16 ∈ small := by
    have eq : x ^ 16 = -(x + x ^ 4) := by linear_combination evenRel
    rw [eq]
    exact small.neg_mem (small.add_mem h0 h2)
  have h5 : x ^ 32 ∈ small := by
    have eq : x ^ 32 = -(x ^ 2 + x ^ 8) := by linear_combination oddRel
    rw [eq]
    exact small.neg_mem (small.add_mem h1 h3)
  have le : Submodule.span K (Set.range fun i : Fin 6 => x ^ (2 ^ i.val)) ≤ small := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simpa using h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  exact (Submodule.finrank_mono le).trans (by
    simpa [small, Set.finrank] using (finrank_range_le_card (R := K) firstFour))

private lemma DegreeSix.even_relation (x : GaloisField 2 6) (ord : orderOf x = 21)
    (trace : Algebra.trace (ZMod 2) (GaloisField 2 6) x⁻¹ = 1) :
    x + x ^ 4 + x ^ 16 = 0 := by
  have xp : x ^ 21 = 1 := ord ▸ pow_orderOf_eq_one x
  have xnz : x ≠ 0 := by intro h; rw [h] at xp; norm_num at xp
  have twoZero : (2 : GaloisField 2 6) = 0 := by
    exact CharP.cast_eq_zero (GaloisField 2 6) 2
  have reduce (m n : ℕ) (modEq : m % 21 = n % 21) : x ^ m = x ^ n := by
    rw [← pow_mod_orderOf x m, ← pow_mod_orderOf x n, ord, modEq]
  have alphaNe : x ^ 7 ≠ 1 := by
    intro h
    have dvd := orderOf_dvd_of_pow_eq_one h
    rw [ord] at dvd
    norm_num at dvd
  have betaNe : x ^ 3 ≠ 1 := by
    intro h
    have dvd := orderOf_dvd_of_pow_eq_one h
    rw [ord] at dvd
    norm_num at dvd
  have alphaGeom := geom_sum_mul (x ^ 7) 3
  rw [← pow_mul] at alphaGeom
  change (∑ i ∈ Finset.range 3, (x ^ 7) ^ i) * (x ^ 7 - 1) = x ^ 21 - 1 at alphaGeom
  rw [xp, sub_self] at alphaGeom
  have alphaZero := (mul_eq_zero.mp alphaGeom).resolve_right (sub_ne_zero.mpr alphaNe)
  have alpha : x ^ 7 + x ^ 14 = 1 := by
    norm_num [Finset.sum_range_succ, ← pow_mul] at alphaZero
    linear_combination alphaZero - twoZero
  have invEq : x⁻¹ = x ^ 20 := by
    calc
      x⁻¹ = x⁻¹ * 1 := by rw [mul_one]
      _ = x⁻¹ * (x * x ^ 20) := by rw [← pow_succ', xp]
      _ = x ^ 20 := by rw [← mul_assoc, inv_mul_cancel₀ xnz, one_mul]
  have sumTrace := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) (GaloisField 2 6) x⁻¹
  rw [trace, map_one, GaloisField.finrank 2 (by decide : 6 ≠ 0), Nat.card_eq_fintype_card,
    ZMod.card, invEq] at sumTrace
  norm_num [Finset.sum_range_succ, ← pow_mul] at sumTrace
  rw [reduce 40 19 (by decide), reduce 80 17 (by decide), reduce 160 13 (by decide),
    reduce 320 5 (by decide), reduce 640 10 (by decide)] at sumTrace
  have multiply : (x ^ 7 + x ^ 14) * (x ^ 3 + x ^ 6 + x ^ 12) = 1 := by
    simp only [add_mul, mul_add, ← pow_add]
    norm_num [reduce 26 5 (by decide)]
    linear_combination -sumTrace
  rw [alpha, one_mul] at multiply
  have betaGeom := geom_sum_mul (x ^ 3) 7
  rw [← pow_mul] at betaGeom
  change (∑ i ∈ Finset.range 7, (x ^ 3) ^ i) * (x ^ 3 - 1) = x ^ 21 - 1 at betaGeom
  rw [xp, sub_self] at betaGeom
  have betaZero := (mul_eq_zero.mp betaGeom).resolve_right (sub_ne_zero.mpr betaNe)
  norm_num [Finset.sum_range_succ, ← pow_mul] at betaZero
  have tri : x ^ 9 + x ^ 15 + x ^ 18 = 0 := by
    linear_combination betaZero - multiply - twoZero
  have shifted := congrArg (fun r => r * x ^ 7) tri
  simp only [zero_mul, add_mul, ← pow_add] at shifted
  norm_num [reduce 22 1 (by decide), reduce 25 4 (by decide)] at shifted
  linear_combination shifted

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro proposed
  obtain ⟨x, order, trace, _, dim⟩ :=
    proposed (ZMod 2) (GaloisField 2 6) 2
      (by rw [Nat.card_eq_fintype_card, ZMod.card])
      (GaloisField.finrank 2 (by decide)) (by decide) 1 1 one_ne_zero
  have ord : orderOf x = 21 := order
  have tr : Algebra.trace (ZMod 2) (GaloisField 2 6) x⁻¹ = 1 := by simpa using trace
  have evenRel := DegreeSix.even_relation x ord tr
  have twice : (2 : GaloisField 2 6) = 0 := CharP.cast_eq_zero (GaloisField 2 6) 2
  have oddRel : x ^ 2 + x ^ 8 + x ^ 32 = 0 := by
    have square := congrArg (fun r => r ^ 2) evenRel
    simp only [add_sq, twice, zero_mul, add_zero, ← pow_mul, zero_pow (by decide : 2 ≠ 0)] at square
    exact square
  have small := DegreeSix.span_bound (K := ZMod 2) x evenRel oddRel
  omega
