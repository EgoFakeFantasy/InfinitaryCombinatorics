import InfinitaryCombinatorics.PCF.PrescribedLawClub

/-!
# A cofinal increasing choice inside a prescribed cut of the height order

There is no assumption that the cut is cofinal in the entire height
order. The bound on any one value must be witnessed *inside* the
cut. This is what permits the least remaining values themselves to
be used as a well ordered index set.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {U : Ideal I} {τ : Cardinal.{u}}

/-- A strictly increasing sequence cofinal in the specified family,
not necessarily in the full product. -/
structure HeightCutChain (U : Ideal I) (D : (I → ℕ) → Prop)
    (θ : Cardinal.{u}) (f : Point θ → I → ℕ) : Prop where
  selected : ∀ x, D (f x)
  strict : ∀ ⦃x y⦄, x < y → U.Eventually fun i => f x i < f y i
  exceeds : ∀ g, D g → ∃ x, U.Eventually fun i => g i < f x i

/-- Extract an increasing cofinal sequence of labels from a family
of minima, indexed by the true order of those minima. The argument
also works if the index of the minima is not a well ordered type. -/
theorem cofinal_minima {Y : Type u} [Nonempty Y] (m : Y → Cardinal.{u})
    (hb : ∀ y, m y < τ) (hs : ∀ y, ∃ z, m y < m z) :
    ∃ (θ : Cardinal.{u}) (_ : θ.IsRegular) (v : Point θ → Y),
      StrictMono (m ∘ v) ∧ ∀ y, ∃ x, m y < m (v x) := by
  classical
  let c (y) : Point τ := Ordinal.ToType.mk ⟨(m y).ord,ord_lt_ord.mpr (hb y)⟩
  have hlt (y z) : c y < c z ↔ m y < m z := by
    rw [← Ordinal.ToType.mk.symm.lt_iff_lt]
    simp only [c,OrderIso.symm_apply_apply,Subtype.mk_lt_mk,ord_lt_ord]
  letI : Nonempty (range c) := (range_nonempty _).to_subtype
  letI : NoMaxOrder (range c) := by
    constructor
    rintro ⟨_,y,rfl⟩
    obtain ⟨z,hz⟩ := hs y
    exact ⟨⟨c z,mem_range_self z⟩,(hlt y z).mpr hz⟩
  have hr : (Order.cof (range c)).IsRegular := by
    rw [← Ordinal.cof_type]
    apply isRegular_cof
    rw [← Ordinal.one_lt_cof_iff,Ordinal.cof_type]
    exact Order.one_lt_cof
  obtain ⟨f,hf,hc⟩ := fundamental (T := range c) rfl
  choose v hv using fun i => (f i).property
  refine ⟨_,hr,v,fun i j hij => (hlt _ _).mp ?_,fun y => ?_⟩
  · rw [hv,hv]
    exact hf hij
  obtain ⟨z,hz⟩ := hs y
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := hc ⟨_,mem_range_self z⟩
  refine ⟨i,(hlt _ _).mp ?_⟩
  rw [hv]
  exact ((hlt _ _).mpr hz).trans_le hi

end InfinitaryCombinatorics.PCF

/-!
## Simultaneous rise of graph heights and cofinality labels

The family of heights is specified by a relation with labels below
τ. If each fibre is strictly bounded inside the family, the local
minima are cofinal in the height order of that family. The resulting
index need not be the cofinality of the full product of naturals.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {U : Ideal I} {τ : Cardinal.{u}}

theorem rising_on_height_cut (hu : U.IsUltrafilterDual)
    {R : (I → ℕ) → Cardinal.{u} → Prop} (hne : ∃ g ν, R g ν)
    (hr : ∀ g ν, R g ν → ν < τ)
    (havoid : ∀ ν, ∃ h, (∃ ρ, R h ρ) ∧ ∀ g, R g ν → U.Eventually fun i => g i < h i) :
    ∃ (θ : Cardinal.{u}) (_ : θ.IsRegular) (f : Point θ → I → ℕ)
      (b : Point θ → Cardinal.{u}),
      HeightCutChain U (fun g => ∃ ν, R g ν) θ f ∧ StrictMono b ∧ ∀ x, R (f x) (b x) := by
  classical
  let Y := {g // ∃ ν, R g ν}
  letI : Nonempty Y := ⟨⟨_,hne.choose_spec⟩⟩
  let T (y : Y) := {ν | ∃ g, R g ν ∧ U.Eventually fun i => y.val i ≤ g i}
  have hn (y) : (T y).Nonempty := by
    obtain ⟨ν,hν⟩ := y.property
    exact ⟨ν,y.val,hν,U.eventually_of_forall fun _ => le_rfl⟩
  let m (y : Y) := wellFounded_lt.min (T y) (hn y)
  choose g hg hge using fun y =>
    show ∃ g, R g (m y) ∧ U.Eventually fun i => y.val i ≤ g i from
      wellFounded_lt.min_mem (T y) (hn y)
  have hstep (y : Y) : ∃ z : Y, m y < m z := by
    obtain ⟨h,hh,hh'⟩ := havoid (m y)
    let z : Y := ⟨h,hh⟩
    have hlt := hh' _ (hg y)
    have hgt : U.Eventually fun i => g y i < g z i :=
      U.eventually_mono (U.eventually_and hlt (hge z)) fun _ p => p.1.trans_le p.2
    have he : m z ∈ T y := ⟨_,hg z,U.eventually_mono (U.eventually_and (hge y) hgt)
      fun _ p => p.1.trans p.2.le⟩
    refine ⟨z,lt_of_le_of_ne (wellFounded_lt.min_le he) ?_⟩
    intro e
    have eq : m y = m z := e
    have hw := hh' _ (eq.symm ▸ hg z : R (g z) (m y))
    exact hu.1.not_eventually_false (U.eventually_mono (U.eventually_and hw (hge z))
      fun _ p => p.1.not_ge p.2)
  obtain ⟨θ,hθ,v,hv,hc⟩ :=
    cofinal_minima m (fun y => hr _ _ (hg y)) hstep
  have hsep (y z : Y) (h : m y < m z) : U.Eventually fun i => g y i < z.val i := by
    apply U.eventually_mono ((hu.eventually_or_eventually_not
      (fun i => z.val i ≤ g y i)).resolve_left (fun hle => h.not_ge ?_))
    · exact fun _ p => lt_of_not_ge p
    exact wellFounded_lt.min_le (show m y ∈ T z from ⟨_,hg y,hle⟩)
  refine ⟨θ,hθ,g ∘ v,m ∘ v,⟨fun x => ⟨_,hg _⟩,fun i j hij => ?_,fun w hw => ?_⟩,hv,
    fun _ => hg _⟩
  · exact U.eventually_mono (U.eventually_and (hsep _ _ (hv hij)) (hge (v j)))
      fun _ p => p.1.trans_le p.2
  obtain ⟨x,hx⟩ := hc ⟨w,hw⟩
  have hh := U.eventually_mono (U.eventually_and (hge ⟨w,hw⟩) (hsep _ _ hx))
    fun _ p => p.1.trans_lt p.2
  exact ⟨x,U.eventually_mono (U.eventually_and hh (hge (v x))) fun _ p => p.1.trans_le p.2⟩

end InfinitaryCombinatorics.PCF
