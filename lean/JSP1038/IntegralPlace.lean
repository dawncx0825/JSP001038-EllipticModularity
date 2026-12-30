import JSP1038.FiniteTensor

-- Adapted from GaussianModel.Foundations.Ideles.{Defs,FiniteCompletions} (constantterm/gln).
noncomputable section
namespace JSP1038.FiniteTensor.Integers
open NumberField IsDedekindDomain Filter Topology Function WithZeroMulInt
set_option maxHeartbeats 1000000
variable {K : Type} [Field K] [NumberField K]
abbrev pnorm (v : Place K) : ℕ := v.asIdeal.absNorm
theorem one_lt_pnorm (v : Place K) : 1 < pnorm v := HeightOneSpectrum.one_lt_absNorm v
variable (v : Place K)
theorem one_lt_pnorm' : (1 : ℝ) < pnorm v := mod_cast one_lt_pnorm v
theorem pnorm_pos : (0 : ℝ) < pnorm v := one_pos.trans (one_lt_pnorm' v)

instance instCharZeroAdicCompletionRingOfIntegers : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective

variable {v}

theorem norm_eq_zpow {y : v.adicCompletion K} {n : ℤ} (h : Valued.v y = WithZero.exp n) : ‖y‖ = (pnorm v : ℝ) ^ n := by
  rw [FinitePlace.norm_def, h, toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change (((pnorm v : NNReal) ^ n : NNReal) : ℝ) = _
  simp

theorem exists_norm_eq_zpow {y : v.adicCompletion K} (h : y ≠ 0) : ∃ n : ℤ, ‖y‖ = (pnorm v : ℝ) ^ n :=
  ⟨_, norm_eq_zpow (WithZero.exp_log (by simpa)).symm⟩

theorem norm_le_zpow_iff {y : v.adicCompletion K} {n : ℤ} : ‖y‖ ≤ (pnorm v : ℝ) ^ n ↔ Valued.v y ≤ WithZero.exp n := by
  rcases eq_or_ne y 0 with rfl | h
  · simpa using (zpow_pos (pnorm_pos v) n).le
  obtain ⟨m, e⟩ : ∃ m : ℤ, Valued.v y = WithZero.exp m := ⟨_, (WithZero.exp_log (by simpa)).symm⟩
  rw [norm_eq_zpow e, e, zpow_le_zpow_iff_right₀ (one_lt_pnorm' v), WithZero.exp_le_exp]

theorem norm_sub_le_max (a b : v.adicCompletion K) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)

theorem norm_sub_lt {a b c : v.adicCompletion K} {ε : ℝ} (p : ‖a - b‖ < ε) (q : ‖c - b‖ < ε) : ‖a - c‖ < ε := by
  simpa using (norm_sub_le_max _ _).trans_lt (max_lt p q)

variable (v)

theorem valued_algebraMap (a : K) : Valued.v (algebraMap K (v.adicCompletion K) a) = v.valuation K a :=
  v.valuedAdicCompletion_eq_valuation' a

theorem norm_le_pow_iff (a : 𝓞 K) (n : ℕ) : ‖algebraMap K (v.adicCompletion K) a‖ ≤ (pnorm v : ℝ)⁻¹ ^ n ↔ a ∈ v.asIdeal ^ n := by
  rw [inv_pow, ← zpow_natCast, ← zpow_neg, norm_le_zpow_iff, valued_algebraMap, ← v.intValuation_le_pow_iff_mem,
    ← v.valuation_of_algebraMap (K := K)]

theorem norm_int_le (a : 𝓞 K) : ‖algebraMap K (v.adicCompletion K) a‖ ≤ 1 := by simpa using norm_le_pow_iff v a 0

theorem norm_nat_le (N : ℕ) : ‖(N : v.adicCompletion K)‖ ≤ 1 := by
  simpa using norm_int_le v (N : 𝓞 K)

theorem norm_nat_le_of_dvd {N M : ℕ} (h : N ∣ M) : ‖(M : v.adicCompletion K)‖ ≤ ‖(N : v.adicCompletion K)‖ := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_nat_le v k)

theorem exists_pow_lt {ε : ℝ} (h : 0 < ε) : ∃ n : ℕ, (pnorm v : ℝ)⁻¹ ^ n < ε :=
  exists_pow_lt_of_lt_one h (inv_lt_one_of_one_lt₀ (one_lt_pnorm' v))

theorem exists_nat_small (S : Finset (Place K)) {ε : Place K → ℝ} (h : ∀ v, 0 < ε v) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ v ∈ S, ‖(N : v.adicCompletion K)‖ < ε v := by
  choose n hn using fun v => exists_pow_lt v (h v)
  refine ⟨∏ v ∈ S, pnorm v ^ n v, Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (one_lt_pnorm v).ne_bot, fun v m =>
    ((norm_nat_le_of_dvd v (Finset.dvd_prod_of_mem _ m)).trans ?_).trans_lt (hn v)⟩
  simpa using (norm_le_pow_iff v _ _).2 (Ideal.pow_mem_pow v.asIdeal.absNorm_mem (n v))

theorem exists_int_near {y : v.adicCompletion K} (h : ‖y‖ ≤ 1) {ε : ℝ} (pos : 0 < ε) : ∃ a : 𝓞 K, ‖y - algebraMap K _ a‖ < ε := by
  obtain ⟨b, hb⟩ := (v.denseRange_algebraMap K).exists_dist_lt y (lt_min pos one_pos)
  rw [dist_eq_norm, lt_min_iff] at hb
  obtain ⟨n, hn⟩ := exists_pow_lt v pos
  have := (norm_sub_le_max _ _).trans (max_le h hb.2.le)
  rw [sub_sub_cancel, Valued.toNormedField.norm_le_one_iff, valued_algebraMap] at this
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer this (.mk0 (WithZero.exp (-n : ℤ)) WithZero.exp_ne_zero)
  refine ⟨a, norm_sub_lt hb.1 (lt_of_le_of_lt ?_ hn)⟩
  rw [← map_sub, inv_pow, ← zpow_natCast, ← zpow_neg, norm_le_zpow_iff, valued_algebraMap]
  exact ha.le

variable (K) in
theorem exists_residues {N : ℕ} (ne : N ≠ 0) : ∃ T : Finset (𝓞 K), ∀ a : 𝓞 K, ∃ b ∈ T, ∀ v : Place K,
    ‖algebraMap K (v.adicCompletion K) b - algebraMap K _ a‖ ≤ ‖(N : v.adicCompletion K)‖ := by
  have := Ring.HasFiniteQuotients.finiteQuotient (I := Ideal.span {(N : 𝓞 K)}) (by simpa)
  refine ⟨(Set.finite_range fun q : 𝓞 K ⧸ Ideal.span {(N : 𝓞 K)} => q.out).toFinset, fun a =>
    ⟨(Ideal.Quotient.mk (Ideal.span {(N : 𝓞 K)}) a).out, by simp, fun v => ?_⟩⟩
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out (Ideal.Quotient.mk (Ideal.span {(N : 𝓞 K)}) a)))
  rw [eq_add_of_sub_eq e]
  simpa using mul_le_of_le_one_right (norm_nonneg (N : v.adicCompletion K)) (norm_int_le v c)

instance instCompactSpaceSubtypeAdicCompletionRingOfIntegersMemValuationSubringAdicCompletionIntegers : CompactSpace (v.adicCompletionIntegers K) := by
  refine isCompact_iff_compactSpace.1 (TotallyBounded.isCompact_of_isClosed (s := (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
    (Metric.totallyBounded_iff.2 fun ε pos => ?_) (Valued.isClosed_valuationSubring _))
  obtain ⟨N, ne, h⟩ := exists_nat_small {v} fun _ => pos
  obtain ⟨T, hT⟩ := exists_residues K ne
  refine ⟨(fun a : 𝓞 K => algebraMap K _ a) '' T, T.finite_toSet.image _, fun y m => ?_⟩
  obtain ⟨a, ha⟩ := exists_int_near v (Valued.toNormedField.norm_le_one_iff.2 m) pos
  obtain ⟨b, m, hb⟩ := hT a
  exact Set.mem_biUnion ⟨b, m, rfl⟩ (mem_ball_iff_norm.2 (norm_sub_lt ha ((hb v).trans_lt (h v (by simp)))))

end JSP1038.FiniteTensor.Integers
