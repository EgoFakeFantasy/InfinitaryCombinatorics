import Formalizations.CHBracket.Selection
import Formalizations.CHBracket.Tower

/-!
# The final Sacks coordinate (Section 8)

The density proof is carried out in the actual Boolean completion of
the library's perfect-set poset. A second formulation extracts the
ordinary set of vertices from any directed family meeting these dense
sets, using compactness of the closed conditions.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set Cardinal Forcing
noncomputable section

def SacksValue (E : Set X) : Sacks.Algebra := ⨆ p : Sacks.Poset, ⨆ _ : p.val ⊆ E, cone p

theorem le_SacksValue {T : Sacks.Poset} {E : Set X} (h : T.val ⊆ E) :
    cone T ≤ SacksValue E := le_iSup_of_le T (le_iSup_of_le h le_rfl)

theorem SacksValue_inter {E F : Set X} (h : SacksValue E ⊓ SacksValue F ≠ ⊥) :
    (E ∩ F).Nonempty := by
  by_contra nh
  apply h
  apply bot_unique
  unfold SacksValue
  rw [iSup_inf_eq]
  refine iSup_le fun p => ?_
  rw [iSup_inf_eq]
  refine iSup_le fun hp => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun q => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun hq => ?_
  by_contra ne
  obtain ⟨r,hr,h'⟩ := cone_compat.mp (fun eq => ne eq.le)
  obtain ⟨z,hz⟩ := r.property.2
  exact nh ⟨z,hp (hr hz),hq (h' hz)⟩

/-- The density notion involves closed sets with real codes, not the
whole original colouring. -/
def TailDense (E : OmegaOne → Set X) : Prop :=
  ∀ T : Sacks.Poset, ∀ ν, ∃ η ≥ ν, ∃ S : Sacks.Poset, S ≤ T ∧ S.val ⊆ E η

theorem force_cofinal {E : OmegaOne → Set X} (dense : TailDense E) (ν : OmegaOne) :
    (⨆ η : Ici ν, SacksValue (E η.val)) = ⊤ := by
  apply top_unique
  refine order_on_cones ?_
  intro T _
  apply cone_le_iSup_iff.mpr
  intro p hp
  obtain ⟨η,le,S,l,hS⟩ := dense p ν
  exact ⟨S,l,⟨η,le⟩,le_SacksValue hS⟩

/-- Only this restricted form of meeting dense sets is needed for
old sequences. -/
def Meets (E : OmegaOne → Set X) (G : Set Sacks.Poset) : Prop :=
  G.Nonempty ∧ DirectedOn (· ≥ ·) G ∧
    ∀ ν, ∃ S ∈ G, ∃ η ≥ ν, S.val ⊆ E η

theorem Meets.cofinal {E : OmegaOne → Set X} {G : Set Sacks.Poset} (h : Meets E G) :
    ∃ z, IsCofinal {η | z ∈ E η} := by
  have : Nonempty G := h.1.to_subtype
  have dir : Directed (· ⊇ ·) (fun p : G => p.val.val) := by
    intro p q
    obtain ⟨r,hr,hp,hq⟩ := h.2.1 _ p.property _ q.property
    exact ⟨⟨r,hr⟩,hp,hq⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun p : G => p.val.val) dir (fun p => p.val.property.2)
      (fun p => p.val.property.1.isClosed.isCompact) (fun p => p.val.property.1.isClosed)
  refine ⟨z,fun ν => ?_⟩
  obtain ⟨S,hs,η,le,sub⟩ := h.2.2 ν
  exact ⟨η,sub (mem_iInter.mp hz ⟨S,hs⟩),le⟩

def ClosedSelection : Prop :=
  ∀ E : OmegaOne → Set X, (∀ i, IsClosed (E i)) → TailDense E → ∃ z, IsCofinal {η | z ∈ E η}

theorem selection_of_meeting
    (h : ∀ E : OmegaOne → Set X, (∀ i, IsClosed (E i)) → TailDense E → ∃ G, Meets E G) :
    ClosedSelection := by
  intro E cl dense
  obtain ⟨_,hg⟩ := h E cl dense
  exact hg.cofinal

theorem cofinal_size {S : Set OmegaOne} (h : IsCofinal S) : #S = ℵ₁ := by
  have co : Order.cof OmegaOne = ℵ₁ :=
    (Ordinal.cof_toType _).trans isRegular_aleph_one.cof_ord
  exact le_antisymm ((mk_set_le _).trans_eq size_one) (co.ge.trans (Order.cof_le h))

namespace Prepared
variable {V C : Type} [LinearOrder V] {c : PairColoring V C} (P : Prepared c)

/-- A Boolean name with unboundedly many indices, every pair of
simultaneously positive indices having one of the two indicated colours. -/
theorem forced :
    (∀ ν : OmegaOne, (⨆ η : Ici ν, SacksValue (P.sets η.val)) = ⊤) ∧
    ∀ i j, i ≠ j → SacksValue (P.sets i) ⊓ SacksValue (P.sets j) ≠ ⊥ →
      c.color (P.points i) (P.points j) = P.colors.1 ∨
      c.color (P.points i) (P.points j) = P.colors.2 := by
  refine ⟨force_cofinal P.dense,fun i j ne co => ?_⟩
  obtain ⟨z,hi,hj⟩ := SacksValue_inter co
  rcases ne.lt_or_gt with lt|gt
  · exact P.edges i j lt z hi hj
  rw [c.symm]
  exact P.edges j i gt z hj hi

theorem extract {z : X} (h : IsCofinal {η | z ∈ P.sets η}) :
    ∃ s : Set V, #s = ℵ₁ ∧ UsesTwo c s P.colors.1 P.colors.2 := by
  refine ⟨P.points '' {η | z ∈ P.sets η},
    (mk_image_eq P.mono.injective).trans (cofinal_size h),?_⟩
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ ne
  rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg P.points e)) with l|l
  · exact P.edges i j l z hi hj
  rw [c.symm]
  exact P.edges j i l z hj hi

include P in
theorem two (select : ClosedSelection) :
    ∃ s : Set V, #s = ℵ₁ ∧ ∃ a b, UsesTwo c s a b := by
  obtain ⟨z,hz⟩ := select P.sets P.closed P.dense
  obtain ⟨s,hs,e⟩ := P.extract hz
  exact ⟨s,hs,_,_,e⟩

end Prepared
end
end InfinitaryCombinatorics.Formalizations.CHBracket
