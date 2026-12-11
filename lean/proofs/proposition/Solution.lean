import Target

private theorem interval_iff_dense {t : ℝ} (ht : 1 ≤ t) {u : ℕ} (hu : 1 ≤ u) :
    IsTDense t u ↔
      ∀ x : ℝ, 1 ≤ x → x < (u : ℝ) →
        ∃ d ∈ u.divisors, x < (d : ℝ) ∧ (d : ℝ) ≤ t * x := by
  have hu0 : u ≠ 0 := by omega
  have ht0 : 0 ≤ t := by linarith
  classical
  constructor
  · intro dense x hx hxu
    let isBelow (d : ℕ) : Prop := (d : ℝ) ≤ x
    let isAbove (d : ℕ) : Prop := x < (d : ℝ)
    let below := u.divisors.filter isBelow
    let above := u.divisors.filter isAbove
    have mem_below (d : ℕ) : d ∈ below ↔ d ∈ u.divisors ∧ isBelow d :=
      Finset.mem_filter (p := isBelow)
    have mem_above (d : ℕ) : d ∈ above ↔ d ∈ u.divisors ∧ isAbove d :=
      Finset.mem_filter (p := isAbove)
    have hx1 : isBelow 1 := by
      dsimp [isBelow]
      simpa only [Nat.cast_one] using hx
    have hbelow : below.Nonempty :=
      ⟨1, (mem_below 1).mpr ⟨Nat.one_mem_divisors.mpr hu0, hx1⟩⟩
    have habove : above.Nonempty :=
      ⟨u, (mem_above u).mpr ⟨Nat.mem_divisors_self u hu0, hxu⟩⟩
    let c := below.max' hbelow
    let e := above.min' habove
    have hc : c ∈ u.divisors ∧ (c : ℝ) ≤ x :=
      (mem_below c).mp (Finset.max'_mem below hbelow)
    have he : e ∈ u.divisors ∧ x < (e : ℝ) :=
      (mem_above e).mp (Finset.min'_mem above habove)
    have hce : c < e := by exact_mod_cast hc.2.trans_lt he.2
    have hconsecutive : ∀ d ∈ u.divisors, ¬ (c < d ∧ d < e) := by
      intro d hd hbetween
      by_cases hdx : (d : ℝ) ≤ x
      · have hd' : d ∈ below := (mem_below d).mpr ⟨hd, hdx⟩
        exact (not_lt_of_ge (below.le_max' d hd')) hbetween.1
      · have hd' : d ∈ above := (mem_above d).mpr ⟨hd, lt_of_not_ge hdx⟩
        exact (not_lt_of_ge (above.min'_le d hd')) hbetween.2
    exact ⟨e, he.1, he.2, (dense c hc.1 e he.1 hce hconsecutive).trans
      (mul_le_mul_of_nonneg_left hc.2 ht0)⟩
  · intro interval c hc e he hce hconsecutive
    have hc_one : (1 : ℝ) ≤ c := by
      exact_mod_cast (show 1 ≤ c from Nat.pos_of_mem_divisors hc)
    have hcu : (c : ℝ) < u := by exact_mod_cast hce.trans_le (Nat.divisor_le he)
    obtain ⟨d, hd, hcd, hdle⟩ := interval c hc_one hcu
    have hcd' : c < d := by exact_mod_cast hcd
    have hed : e ≤ d := le_of_not_gt (fun hde => hconsecutive d hd ⟨hcd', hde⟩)
    exact (show (e : ℝ) ≤ d by exact_mod_cast hed).trans hdle

theorem wishpool_solution : wishpool_target_prop := by
  intro t ht
  refine ⟨fun u hu => interval_iff_dense ht hu, ?_⟩
  intro u p hu dense hp hpu
  have hup : 1 ≤ u * p := Nat.mul_pos (by omega) (by omega)
  have ht0 : 0 ≤ t := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have interval := (interval_iff_dense ht hu).mp dense
  apply (interval_iff_dense ht hup).mpr
  intro x hx hxup
  by_cases hxu : x < (u : ℝ)
  · obtain ⟨d, hd, hxd, hdtx⟩ := interval x hx hxu
    refine ⟨d, Nat.mem_divisors.mpr ⟨?_, by omega⟩, hxd, hdtx⟩
    exact (Nat.dvd_of_mem_divisors hd).trans (Nat.dvd_mul_right u p)
  by_cases hxp : x < (p : ℝ)
  · refine ⟨p, Nat.mem_divisors.mpr ⟨Nat.dvd_mul_left p u, by omega⟩, hxp, ?_⟩
    exact hpu.trans (mul_le_mul_of_nonneg_left (le_of_not_gt hxu) ht0)
  have hx' : x < (u : ℝ) * p := by simpa only [Nat.cast_mul] using hxup
  have hdiv_one : 1 ≤ x / (p : ℝ) := by
    apply (le_div_iff₀ hp0).mpr
    simpa only [one_mul] using le_of_not_gt hxp
  have hdiv_u : x / (p : ℝ) < u := (div_lt_iff₀ hp0).mpr hx'
  obtain ⟨d, hd, hxd, hdtx⟩ := interval (x / p) hdiv_one hdiv_u
  refine ⟨d * p, Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right
    (Nat.dvd_of_mem_divisors hd) p, by omega⟩, ?_, ?_⟩
  · simpa only [Nat.cast_mul] using (div_lt_iff₀ hp0).mp hxd
  · have hm := mul_le_mul_of_nonneg_right hdtx hp0.le
    rw [mul_assoc, div_mul_cancel₀ x hp0.ne'] at hm
    simpa only [Nat.cast_mul] using hm
