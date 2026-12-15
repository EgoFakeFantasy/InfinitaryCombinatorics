import InfinitaryCombinatorics.PCF.Refinement

/-! Shelah's cov vs. pp theorem, in the configuration of Eisworth,
Covering numbers and pcf theory, Theorem 1. Both size bounds κ and θ
are inclusive. The number of covering pieces is strictly below σ. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X : Type u} {κ θ σ M ν τ : Cardinal.{u}}

/-- No family of < τ blocks, each of size < ν, can σ-cover every
θ-small set. In particular the blocks need not have a common size
bound below ν. -/
theorem GammaRep.escape (ht : GammaRep ν θ σ τ) (hl : ν ≤ #X)
    {P : Set (Set X)} (hp : #P < τ) (hsize : ∀ C ∈ P, #C < ν) :
    ∃ S : Set X, #S ≤ θ ∧ ∀ F : Set (Set X), F ⊆ P → #F < σ → ¬ S ⊆ ⋃₀ F := by
  classical
  obtain ⟨hτ,I,a,J,hi,_,hr,ha,hj,hc,htail,htcf⟩ := ht
  have emb (i) : Nonempty (Point (a i) ↪ X) :=
    (show #(Point (a i)) ≤ #X from (mk_ord_toType _).trans_le ((ha i).le.trans hl))
  let e (i) := Classical.choice (emb i)
  have coord (C : P) (i) : ∃ b : Point (a i), #C.val < a i →
      ∀ x, e i x ∈ C.val → x < b := by
    by_cases h : #C.val < a i
    · let Z := (e i) ⁻¹' C.val
      let f : Z → C.val := fun z => ⟨e i z.val,z.property⟩
      have hin : Function.Injective f := fun x y h =>
        Subtype.ext ((e i).injective (congrArg Subtype.val h))
      obtain ⟨b,hb⟩ := strict_bound (hr i)
        ((mk_le_of_injective hin).trans_lt h)
        (fun z : Z => z.val)
      exact ⟨b,fun _ x hx => hb ⟨x,hx⟩⟩
    · exact ⟨Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩,fun h' => (h h').elim⟩
  choose b hb using coord
  obtain ⟨s⟩ := htcf.hasScaleWitness
  choose p he using fun C => s.cofinal (b C)
  obtain ⟨t,hb'⟩ := strict_bound hτ hp p
  let g (i : I) := e i (s.seq t i)
  have small (C : Set X) (hC : C ∈ P) : J.Small (fun i => g i ∈ C) := by
    let c : P := ⟨C,hC⟩
    have hle := (frame a J).eventuallyLe_trans (he c) (s.eventuallyLe_of_lt (hb' c))
    exact J.subset_small (J.eventually_and (htail #C (hsize C hC)) hle) fun i hi h =>
      (hb c i h.1 _ hi).not_ge h.2
  refine ⟨range g,mk_range_le.trans hi,fun F hF hf hs => ?_⟩
  apply hj
  apply J.subset_small (hc hf (fun C : F => {i | g i ∈ C.val})
    (fun C => small _ (hF C.property)))
  intro i _
  obtain ⟨C,hC,hi⟩ := mem_sUnion.mp (hs (mem_range_self i))
  exact mem_iUnion.mpr ⟨⟨C,hC⟩,hi⟩

theorem CoverBound.rep_le (h : CoverBound X κ θ σ M)
    (hv : κ < ν) (hl : ν ≤ #X) (ht : GammaRep ν θ σ τ) : τ ≤ M := by
  obtain ⟨P,hp,hsize,hcov⟩ := h
  by_contra! hlt
  obtain ⟨S,hs,he⟩ := ht.escape hl (hp.trans_lt hlt) (fun C hc => (hsize C hc).trans_lt hv)
  obtain ⟨F,hF,hf,h'⟩ := hcov S hs
  exact he F hF hf h'

noncomputable def covSize (X : Type u) (κ θ σ : Cardinal.{u}) :=
  sInf {M | CoverBound X κ θ σ M}

theorem covSize_spec (ht : θ ≤ κ) (hs : 1 < σ) :
    IsLeast {M | CoverBound X κ θ σ M} (covSize X κ θ σ) := by
  let P := {C : Set X | #C ≤ κ}
  have h : CoverBound X κ θ σ #P := by
    refine ⟨P,le_rfl,fun _ h => h,fun S hS => ⟨{S},singleton_subset_iff.mpr
      (hS.trans ht),by simpa using hs,by simp⟩⟩
  obtain ⟨M,hM,hm⟩ := Cardinal.lt_wf.has_min {M | CoverBound X κ θ σ M} ⟨_,h⟩
  have he : IsLeast {M | CoverBound X κ θ σ M} M :=
    ⟨hM,fun _ h' => le_of_not_gt (hm _ h')⟩
  exact (show covSize X κ θ σ = M from he.csInf_eq).symm ▸ he

def GammaValues (L κ θ σ : Cardinal.{u}) : Set Cardinal.{u} :=
  {r | ∃ ν, κ < ν ∧ ν ≤ L ∧ ν.IsSingular ∧ σ ≤ ν.ord.cof ∧ ν.ord.cof ≤ θ ∧
    r = ppGamma ν θ σ}

theorem cov_pp (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hst : σ ≤ θ)
    (ht : θ ≤ κ) (hl : κ < #X) :
    covSize X κ θ σ = #X + sSup (GammaValues #X κ θ σ) := by
  have hk := hs.aleph0_le.trans (hst.trans ht)
  have hL := hk.trans hl.le
  have h1 := one_lt_aleph0.trans hu
  have h := covSize_spec (X := X) ht h1
  have hc : CoverBound X κ θ σ (covSize X κ θ σ) := h.1
  have hbase := hc.base hk hl (h1.le.trans hst)
  have hub : covSize X κ θ σ ∈ upperBounds (GammaValues #X κ θ σ) := by
    rintro r ⟨ν,hν,hv,_,_,_,rfl⟩
    exact csSup_le' (s := {τ | GammaRep ν θ σ τ}) fun _ h' => hc.rep_le hν hv h'
  rw [add_eq_max hL]
  refine le_antisymm (h.2 ?_) (max_le hbase (csSup_le' hub))
  apply cover_of_gamma hk ht hl hs hu (le_max_left _ _)
  intro ν hν hv τ hτ
  obtain ⟨lo,hi⟩ := hτ.cof_bounds
  have sing : ν.IsSingular := ⟨hk.trans hν.le,(hi.trans_lt (ht.trans_lt hν)).ne⟩
  exact (hτ.le_pp sing.pos.ne').trans ((le_csSup ⟨_,hub⟩
    ⟨ν,hν,hv,sing,lo,hi,rfl⟩).trans (le_max_right _ _))

end InfinitaryCombinatorics.PCF
