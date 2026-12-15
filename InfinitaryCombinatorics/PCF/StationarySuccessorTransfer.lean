import InfinitaryCombinatorics.PCF.NormalSpectrum
import InfinitaryCombinatorics.PCF.PpClubDichotomy
import InfinitaryCombinatorics.PCF.GammaNoHoles

/-!
# Finite successor bounds for normal products

The stationary upper bound used in Gitik, Schindler and Shelah,
Sh:805, Theorem 2.8. We first prove the bound for every normal
ideal, by lowering the profile on that very ideal. No bound on
the pseudopower, or even progressivity at the discarded coordinates,
is used in this step.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a b : I → Cardinal.{u}} {J : Ideal I}
  {κ ν μ δ τ : Cardinal.{u}} {n : ℕ}

/-- The finite cardinal successor tower, starting at height zero. -/
noncomputable def finStep (κ : Cardinal.{u}) (n : ℕ) : Cardinal.{u} :=
  Order.succ^[n] κ

@[simp] theorem finStep_zero (κ : Cardinal.{u}) : finStep κ 0 = κ := rfl

theorem finStep_succ (κ : Cardinal.{u}) (n : ℕ) :
    finStep κ (n+1) = Order.succ (finStep κ n) :=
  Function.iterate_succ_apply' _ _ _

theorem finStep_strictMono (κ : Cardinal.{u}) : StrictMono (finStep κ) := by
  apply strictMono_nat_of_lt_succ
  intro m
  rw [finStep_succ]
  exact Order.lt_succ _

theorem le_finStep (κ : Cardinal.{u}) (n : ℕ) : κ ≤ finStep κ n :=
  (finStep_strictMono κ).monotone (Nat.zero_le n)

theorem lt_finStep_succ (κ : Cardinal.{u}) (n : ℕ) : κ < finStep κ (n+1) :=
  finStep_strictMono κ (Nat.zero_lt_succ n)

theorem finStep_regular (h : ℵ₀ ≤ κ) (n : ℕ) : (finStep κ (n+1)).IsRegular := by
  rw [finStep_succ]
  exact isRegular_succ (h.trans (le_finStep _ _))

theorem finStep_lt (h : κ < μ) (hm : μ.IsSingular) (n : ℕ) : finStep κ n < μ := by
  induction n with
  | zero => exact h
  | succ n ih => rw [finStep_succ]; exact hm.isSuccLimit.succ_lt ih

theorem mem_finStep_interval (h : κ < ν) (hb : ν ≤ finStep κ n) :
    ∃ j : Fin n, ν = finStep κ (j.val+1) := by
  induction n with
  | zero => exact (h.not_ge hb).elim
  | succ n ih =>
    rcases hb.eq_or_lt with he | hl
    · exact ⟨Fin.last n,he⟩
    rw [finStep_succ] at hl
    obtain ⟨j,hj⟩ := ih (Order.lt_succ_iff.mp hl)
    exact ⟨j.castSucc,hj⟩

/-- If two regular profiles have distinct true cofinalities on the
same ideal, their coincidence set is small. -/
theorem tcf_disagreement (ha : ∀ i, (a i).IsRegular) (hb : ∀ i, (b i).IsRegular)
    (ht : τ.IsRegular) (hl : ν.IsRegular) (hne : τ ≠ ν)
    (h : HasTrueCofinality (frame a J) (length τ))
    (g : HasTrueCofinality (frame b J) (length ν)) :
    J.Eventually fun i => a i ≠ b i := by
  let T : Set I := {i | a i = b i}
  have hT : J.Small (· ∈ T) := by
    by_contra hn
    have hj := (J.localize_isProper_iff (· ∈ T)).mpr hn
    obtain ⟨s⟩ := strict_scale_of_tcf ha h ht
    obtain ⟨v⟩ := strict_scale_of_tcf hb g hl
    have he : (J.localize (· ∈ T)).Eventually fun i => a i = b i :=
      J.subset_small J.empty_small fun _ hi => hi.1 hi.2
    have h₁ := tcf_of_scale a ht ((s.withLargerIdeal _ (J.le_localize (· ∈ T))).toScale hj)
    have h₂ := tcf_of_scale b hl ((v.withLargerIdeal _ (J.le_localize (· ∈ T))).toScale hj)
    exact hne (unique_tcf b (tcf_of_eventual_eq ha hb hj ht he h₁) h₂)
  exact J.subset_small hT fun _ hi => Classical.byContradiction hi

variable {k d : Point δ → Cardinal.{u}} {K : Ideal (Point δ)}

/-- On a normal ideal, regular factors tending to the limit must
eventually dominate the continuous cut, not merely every constant. -/
theorem IsNormalIdeal.above_cut (hn : IsNormalIdeal K)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hl : δ < μ) (hk : ∀ i, k i < μ)
    (hc : ContinuousBelow k) (hr : ∀ i, (d i).IsRegular)
    (he : ∀ ρ < μ, K.Eventually fun i => ρ < d i) :
    K.Eventually fun i => k i < d i := by
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  have hL := strictLimitPoints_isClub hcf (show IsCofinal (univ : Set (Point δ)) from
    fun i => ⟨i,mem_univ _,le_rfl⟩)
  have hlim : K.Eventually fun i => Order.IsSuccLimit i :=
    hn.2 {i | ¬ Order.IsSuccLimit i} ⟨_,hL,fun _ hi h => h (isSuccLimit_of_mem_strictLimitPoints_univ hi)⟩
  have hg := hn.eventually_diag (P := fun j i => k j < d i) (fun j => he _ (hk j))
  refine K.eventually_mono (K.eventually_and (K.eventually_and hlim hg) (he _ hl)) ?_
  rintro i ⟨⟨hi,hs⟩,hh⟩
  have hb : #(Iio i) < (d i).ord.cof := (initial_small i).trans (hh.trans_eq (hr i).cof_ord.symm)
  have ht : (⨆ j : Iio i, k j.val) < d i :=
    iSup_lt_of_lt_cof_ord hb (fun j => hs j.val j.property)
  by_contra! hn'
  obtain ⟨j,hj,hlt⟩ := hc i hi _ (ht.trans_le hn')
  exact hlt.not_ge (le_ciSup (f := fun j : Iio i => k j.val)
    ⟨μ,forall_mem_range.mpr fun j => (hk j.val).le⟩ ⟨j,hj⟩)

/-- Finite successor transfer. In the successor step use the lower
true cofinality on the *same* ideal to force a strict pointwise drop
off a small set. The base case is normal diagonal domination. -/
theorem IsNormalIdeal.tcf_le_finStep (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hl : δ < μ)
    (hm : μ.IsSingular) (hk : ∀ i, k i < μ) (hc : ContinuousBelow k)
    (hr : ∀ i, (d i).IsRegular) (hb : ∀ i, d i < μ)
    (hj : K.IsProper) (hn : IsNormalIdeal K)
    (he : ∀ ρ < μ, K.Eventually fun i => ρ < d i)
    (hw : K.Eventually fun i => d i ≤ finStep (k i) n)
    (ht : τ.IsRegular) (h : HasTrueCofinality (frame d K) (length τ)) :
    τ ≤ finStep μ n := by
  induction n generalizing d τ with
  | zero =>
    have hg := hn.above_cut hd hu hl hk hc hr he
    exact (hj.not_eventually_false
      (K.eventually_mono (K.eventually_and hg hw) (fun _ p => p.1.not_ge p.2))).elim
  | succ n ih =>
    by_contra! hlt
    have hreg := finStep_regular hm.aleph0_le n
    have hsize : #(Point δ) < μ := (mk_ord_toType _).trans_lt hl
    obtain ⟨b,hr',hle,he',htcf⟩ := OrdinalProduct.profile_of_directed hm hsize hr hb hj he
      hreg (lt_finStep_succ μ n) (directed_of_tcf hr ht h hlt.le)
    have hne := tcf_disagreement hr' hr hreg ht hlt.ne htcf h
    have hw' : K.Eventually fun i => b i ≤ finStep (k i) n := by
      refine K.eventually_mono (K.eventually_and hw hne) fun i p => ?_
      have hlt' := ((hle i).lt_of_ne p.2).trans_le p.1
      rw [finStep_succ] at hlt'
      exact Order.lt_succ_iff.mp hlt'
    have hbound := ih hr' (fun i => (hle i).trans_lt (hb i)) he' hw' hreg htcf
    exact ((finStep_strictMono μ (Nat.lt_succ_self n)).not_ge hbound).elim

end InfinitaryCombinatorics.PCF
