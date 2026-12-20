import InfinitaryCombinatorics.InnerModel.Tables.ReadRows

/-! # The internal cofinality bound is the order cofinality bound -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Tables
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open YesMetaZFC.SetTheory.Combinatorics Invariants PCF TBE.PsiSpace.Stars
variable {X : Type} {A D : V.{0}.Domain} (e : Presents X A) (pow : V.IsPowerSetOf D A)

def familyCode (H : Set (Table X)) : V.{0}.Domain := collect fun i : H => rowCode e pow i.val

def familyPres (H : Set (Table X)) : Presents H (familyCode e pow H) where
  code i := rowCode e pow i.val
  inj _ _ eq := Subtype.ext (rowCode_inj e pow eq)
  mem := mem_collect _

theorem cofinal_iff (H : Set (Table X)) :
    RowBase (pairs zf) naturals D (familyCode e pow H) ↔ IsCofinal H := by
  constructor
  · intro h T
    obtain ⟨B, m, above⟩ := h.2 _ (rowCode_row e pow T)
    obtain ⟨S, rfl⟩ := ((familyPres e pow H).mem _).mp m
    exact ⟨S.val, S.property, (rowLe_iff e pow).mp above⟩
  intro h
  constructor
  · intro B m
    obtain ⟨S, rfl⟩ := ((familyPres e pow H).mem _).mp m
    exact rowCode_row e pow S.val
  intro R row
  obtain ⟨T, rfl⟩ := rowCode_read e pow row
  obtain ⟨S, m, high⟩ := h T
  exact ⟨_, (familyPres e pow H).point ⟨S, m⟩, (rowLe_iff e pow).mpr high⟩

include e pow in
theorem rowBound_read (θ : Cardinal.{0}) :
    RowBound (pairs zf) naturals D (ordinals.val θ.ord) ↔ Order.cof (Table X) ≤ θ := by
  constructor
  · rintro ⟨F, size, base⟩
    let H := {T : Table X | V.mem (rowCode e pow T) F}
    have eq : F = familyCode e pow H := by
      apply zf.1.eq_of_same_members
      intro x
      rw [(familyPres e pow H).mem]
      constructor
      · intro m
        obtain ⟨T, rfl⟩ := rowCode_read e pow (base.1 x m)
        exact ⟨⟨T, m⟩, rfl⟩
      rintro ⟨T, rfl⟩
      exact T.property
    rw [eq] at size base
    exact (Order.cof_le ((cofinal_iff e pow H).mp base)).trans
      (((familyPres e pow H).bound_iff θ).mp size)
  intro h
  obtain ⟨H, co, eq⟩ := Order.exists_cof_eq (Table X)
  exact ⟨_, ((familyPres e pow H).bound_iff θ).mpr (eq.trans_le h),
    (cofinal_iff e pow H).mpr co⟩

end InfinitaryCombinatorics.DoddJensen.Tables
