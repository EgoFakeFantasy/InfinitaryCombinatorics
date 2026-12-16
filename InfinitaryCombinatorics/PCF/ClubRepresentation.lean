import InfinitaryCombinatorics.PCF.StrongSpectrum
import InfinitaryCombinatorics.PCF.ClubGuess

/-!
# Club representation on prescribed successors

Abraham–Magidor, Theorem 2.23 and Exercise 4.17. Along any cofinal
sequence continuous from below at limit indices, the regular profile at
μ⁺ must agree with the successor factors on a club. We shrink this club
inside a generator before passing to pointwise cofinality.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a b : I → Cardinal.{u}} {J : Ideal I}
  {κ μ τ : Cardinal.{u}}

/-- Pointwise agreement on a co-large set preserves true cofinality
without choosing arbitrary extensions of sections off that set. -/
theorem tcf_of_eventual_eq (ha : ∀ i, (a i).IsRegular) (hb : ∀ i, (b i).IsRegular)
    (hj : J.IsProper) (ht : τ.IsRegular) (he : J.Eventually fun i => a i = b i)
    (h : HasTrueCofinality (frame a J) (length τ)) :
    HasTrueCofinality (frame b J) (length τ) := by
  let S := {i | a i = b i}
  have h' := (tcf_iff_restrict ha hj ht (S := S) he).mp h
  have eq : (fun i : S => a i.val) = fun i : S => b i.val := funext fun i => i.property
  rw [eq] at h'
  exact (tcf_iff_restrict hb hj ht (S := S) he).mpr h'

/-- A regular profile cofinal along the tails cannot miss the successor
factor on a stationary set of continuous indices. -/
theorem profile_agrees_on_club (hk : κ.IsRegular) (hu : ℵ₀ < κ) (hl : κ < μ)
    {c d : Point κ → Cardinal.{u}} (hc : ∀ i, c i < μ)
    (hcont : ∀ j ∈ StrictLimitPoints (univ : Set (Point κ)), c j ≤ ⨆ i : Iio j, c i.val)
    (hr : ∀ i, (d i).IsRegular) (hle : ∀ i, d i ≤ Order.succ (c i))
    (hd : ∀ ρ < μ, ∃ i, ∀ j ≥ i, ρ < d j) :
    ∃ C : Set (Point κ), IsClub C ∧ ∀ j ∈ C, d j = Order.succ (c j) := by
  letI := point_nonempty hk
  letI := Cardinal.noMaxOrder hk.aleph0_le
  have hn : Order.cof (Point κ) ≠ ℵ₀ := ((Ordinal.cof_toType _).trans hk.cof_ord).trans_ne hu.ne'
  choose f hf using fun i => hd (c i) (hc i)
  obtain ⟨i₀,hi₀⟩ := hd κ hl
  have hD := diagonalClubHypothesis_of_small_initial_segments hn
    (smallInitialSegments_ord_toType_of_isRegular hk) (fun i => Ici (f i)) (fun _ => PcfProject.isClub_Ici _)
  have hL := strictLimitPoints_isClub hn (show IsCofinal (univ : Set (Point κ)) from
    fun i => ⟨i,mem_univ _,le_rfl⟩)
  refine ⟨_,(hD.inter hn hL).inter hn (PcfProject.isClub_Ici i₀),fun j hj => ?_⟩
  have hs : #(Iio j) < (d j).ord.cof := (initial_small j).trans
    ((hi₀ j hj.2).trans_eq (hr j).cof_ord.symm)
  have hlt : (⨆ i : Iio j, c i.val) < d j :=
    iSup_lt_of_lt_cof_ord hs (fun i => hf i.val j (hj.1.1 i.val i.property))
  exact le_antisymm (hle j) (Order.succ_le_of_lt ((hcont j hj.1.2).trans_lt hlt))

/-- For prescribed successor factors a generator for μ⁺ contains a club.
This is the upper bound, with no extra power-set assumption. -/
theorem club_in_succ_generator (hm : μ.IsSingular) (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    {c : Point κ → Cardinal.{u}} (hp : ∀ i, κ ≤ c i)
    (ha : Factors (fun i => Order.succ (c i)) μ)
    (hcont : ∀ j ∈ StrictLimitPoints (univ : Set (Point κ)), c j ≤ ⨆ i : Iio j, c i.val) :
    ∃ B C : Set (Point κ), Generates (fun i => Order.succ (c i)) (Order.succ μ) B ∧
      IsClub C ∧ C ⊆ B := by
  classical
  let I := Point κ
  letI := point_nonempty hk
  letI := Cardinal.noMaxOrder hk.aleph0_le
  let a (i : I) := Order.succ (c i)
  let J := SetIdeal.ofFilter (Filter.atTop : Filter I)
  have hj : J.IsProper := by
    rw [← SetIdeal.dual_neBot_iff,SetIdeal.dual_ofFilter]
    infer_instance
  have hsize : #I = κ := mk_ord_toType _
  have hs (i) : κ < a i := Order.lt_succ_of_le (hp i)
  have hl : κ < μ := (hs (Classical.arbitrary I)).trans (ha.below _)
  have hi : #I < μ := hsize.trans_lt hl
  have hd : (frame a J).PointwiseStrictDirectedBelow (Order.succ μ) := by
    intro Y hy f
    obtain ⟨g,hg⟩ := ha.directed hi (Order.lt_succ_iff.mp hy) f
    refine ⟨g,fun y => ?_⟩
    obtain ⟨i,h⟩ := hg y
    exact (tail_eventually_iff (I := I)).mpr ⟨i,fun j hj' => ⟨(h j hj').le,(h j hj').not_ge⟩⟩
  have ht := isRegular_succ hm.aleph0_le
  obtain ⟨d,hr,hle,he,h⟩ := OrdinalProduct.profile_of_directed hm hi
    ha.regular ha.below hj (fun ρ hρ => tail_eventually_iff.mpr (ha.tend _ hρ)) ht
    (Order.lt_succ _) hd
  obtain ⟨C,hC,hEq⟩ := profile_agrees_on_club hk hu hl
    (fun i => (Order.lt_succ _).trans (ha.below i)) hcont hr hle
    (fun ρ hρ => tail_eventually_iff.mp (he ρ hρ))
  let K := J.localize (· ∈ C)
  have hK : K.IsProper := by
    apply (J.localize_isProper_iff (· ∈ C)).mpr
    intro hsmall
    have hn : J.Eventually fun i => i ∉ C := J.subset_small hsmall fun _ h' => not_not.mp h'
    obtain ⟨i,hi'⟩ := tail_eventually_iff.mp hn
    obtain ⟨j,hj',hij⟩ := hC.isCofinal i
    exact hi' j hij hj'
  have hKC : K.Eventually (· ∈ C) := J.subset_small J.empty_small fun _ h' => h'.1 h'.2
  obtain ⟨s⟩ := strict_scale_of_tcf hr h ht
  have hw := tcf_of_scale d ht ((s.withLargerIdeal K (J.le_localize (· ∈ C))).toScale hK)
  have ha' := tcf_of_eventual_eq hr ha.regular hK ht (K.eventually_mono hKC hEq) hw
  have high (i) := hsize.trans_lt (hs i)
  obtain ⟨B,hB⟩ := progressive_generator ha.regular high (possible_of_tcf ha.regular hK ht ha')
  have heB := hB.eventually_of_tcf ha.regular high ht ha'
  have he' : J.Eventually fun i => i ∈ C → i ∈ B :=
    J.subset_small heB fun _ h' => And.comm.mp (Classical.not_imp.mp h')
  obtain ⟨i,hi'⟩ := tail_eventually_iff.mp he'
  have hn : Order.cof (Point κ) ≠ ℵ₀ := ((Ordinal.cof_toType _).trans hk.cof_ord).trans_ne hu.ne'
  exact ⟨B,_,hB,hC.inter hn (PcfProject.isClub_Ici i),fun j h' => hi' j h'.2 h'.1⟩

/-- Representation theorem, with the same club for the maximum,
the true cofinality modulo J<μ, and the ordinary tail scale. -/
theorem club_representation (hm : μ.IsSingular) (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    {c : Point κ → Cardinal.{u}} (hp : ∀ i, κ ≤ c i)
    (ha : Factors (fun i => Order.succ (c i)) μ)
    (hcont : ∀ j ∈ StrictLimitPoints (univ : Set (Point κ)), c j ≤ ⨆ i : Iio j, c i.val) :
    ∃ C : Set (Point κ), IsClub C ∧
      let a (i : C) := Order.succ (c i.val)
      IsGreatest {ν | Possible a ν} (Order.succ μ) ∧
      HasTrueCofinality (frame a (belowIdeal a μ)) (length (Order.succ μ)) ∧
      Nonempty (TailScale a (Point (Order.succ μ))) := by
  obtain ⟨B,C,hB,hC,hsub⟩ := club_in_succ_generator hm hk hu hp ha hcont
  letI := point_nonempty hk
  obtain ⟨z,hz,_⟩ := hC.isCofinal (Classical.arbitrary (Point κ))
  letI : Nonempty C := ⟨⟨z,hz⟩⟩
  let a (i : C) := Order.succ (c i.val)
  have hc : Factors a μ := by
    refine ⟨fun i => ha.regular i.val,fun i => ha.below i.val,?_⟩
    intro ρ hρ
    obtain ⟨i,hi⟩ := ha.tend ρ hρ
    obtain ⟨j,hj,hij⟩ := hC.isCofinal i
    exact ⟨⟨j,hj⟩,fun y hy => hi y.val (hij.trans hy)⟩
  have high (i : C) : #C < a i :=
    (mk_set_le C).trans_lt ((mk_ord_toType κ).trans_lt (Order.lt_succ_of_le (hp i.val)))
  have hi : #C < μ := (high ⟨z,hz⟩).trans (ha.below z)
  have upper (ν) (hν : Possible a ν) : ν ≤ Order.succ μ := by
    have h := (possible_restrict_iff ha.regular C).mp hν
    exact hB.possible_le ha.regular ((possible_restrict_iff ha.regular B).mpr (h.mono hsub))
  obtain ⟨ν,hν,hl⟩ := hc.possible_above hi
  have eq := le_antisymm (upper ν hν) (Order.succ_le_of_lt hl)
  have hm' : Possible a (Order.succ μ) := eq ▸ hν
  obtain ⟨_,htcf⟩ := pointwise_maximum hc.regular high
  rw [pointwise_cof hc.regular high hm' upper,
    no_jump_indexed hc.regular (show ¬ Possible a μ from fun h => hm.not_isRegular h.1)] at htcf
  exact ⟨C,hC,⟨hm',fun {_} => upper _⟩,htcf,hc.scale_of_spectrum hi high upper⟩

end InfinitaryCombinatorics.PCF
