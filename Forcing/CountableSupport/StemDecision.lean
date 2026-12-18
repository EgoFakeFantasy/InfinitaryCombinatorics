import FinitePatterns
import StemChain
import CenteredValue

/-! Finite support rows with a predetermined natural stem at every active coordinate. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Centered
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j o α β δ γ κ τ σ θ ν ρ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

variable (M : Structure.{u}) in
set_predicate Label_d / label_m (x s) in M :=
  ⟪∃ F, kpair_sat_l(x,s,F)⟫

noncomputable def first : Formula 1 2 := label_m (.bound 1) .newest

theorem first_closed : first.FreeClosed := label_m_freeClosed _ _ rfl rfl

attribute [local simp] first_closed in
variable (M : Structure.{u}) in
set_predicate Known_d / known_m (B R b a x s) in M
    using (2 : Nat), first, first_closed :=
  ⟪∃ z, check_sat_l(b,s,z) ∧ force_at_anchor_sat_l(rowₛ[z,x],B,R,B,a,x)⟫

section
variable (J : kpair_convention_l.Interpretation M)

set_predicate Assigned_d / assigned_m (F K b p i x s) in M using J :=
  ⟪∃ B R a, entry_sat_l(i,B,F) ∧ entry_sat_l(i,R,K) ∧
    Formula.satisfies_isRestriction_iff(a,p,i) ∧ known_sat_l(B,R,b,a,x,s)⟫

set_predicate Determined_d / determined_m (F K b S p) in M using J :=
  ⟪∀ i x, entry_sat_l(i,x,p) → ∃ s ∈ S, assigned_sat_l(F,K,b,p,i,x,s)⟫

set_predicate Marked_d / marked_m (F K b S E c p) in M using J :=
  ⟪∀ i x, entry_sat_l(i,x,p) → ∃ s ∈ S, assigned_sat_l(F,K,b,p,i,x,s) ∧
    answer_sat_l(E,c,i,s)⟫

end

theoremₛ assigned_cut (cut : M.IsRestrictionOf pairs a p α)
    (sub : M.MemberSubset i α) :
    Assigned_d pairs F K b a i x s ↔ Assigned_d pairs F K b p i x s := by
  have same (d) : M.IsRestrictionOf pairs d a i ↔ M.IsRestrictionOf pairs d p i := by
    refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun y => ?_
    have eq : (M.mem j i ∧ ent j y a) ↔ (M.mem j i ∧ ent j y p) :=
      and_congr_right fun ji => (cut.2 j y).trans (and_iff_right (sub j ji))
    exact iff_congr Iff.rfl eq
  exact exists_congr fun B => exists_congr fun R => exists_congr fun d =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr (same d) Iff.rfl))

theoremₛ marked_cut (ord : M.IsOrdinal α) (cut : M.IsRestrictionOf pairs a p α)
    (mark : Marked_d pairs F K b S E c p) : Marked_d pairs F K b S E c a := by
  intro i x ix
  obtain ⟨hi, active⟩ := (cut.2 i x).mp ix
  obtain_dep ⟨s, hs, known, key⟩ := mark i x active
  exact ⟨s, hs, (assigned_cut Z cut (ord.transitive.memberSubset hi)).mpr known, key⟩

theoremₛ append_cut (row : Row_d M α a) (app : Row_append_d M α t a x p) :
    M.IsRestrictionOf pairs a p α :=
  ⟨row.graph, row_append_prefix_l (KP.mem_irrefl_d kp α) row app⟩

theoremₛ assigned_top (sys : Row_system_d pairs δ F K b)
    (hb : ent α B F) (hr : ent α R K) (cut : M.IsRestrictionOf pairs a p α)
    (key : Assigned_d pairs F K b p α x s) : Known_d M B R b a x s := by
  obtain_dep ⟨B', R', d, hb', hr', dd, force⟩ := key
  have eb := sys.conditions.2.1.2 _ _ _ hb' hb
  have er := sys.relations.2.1.2 _ _ _ hr' hr
  have eq := entry_ext_l M Z.1 dd.1 cut.1 (fun i y => (dd.2 i y).trans (cut.2 i y).symm)
  subst B' R' d
  exact force

theoremₛ append_determined (ord : M.IsOrdinal α) (hb : ent α B F) (hr : ent α R K)
    (row : Row_d M α a) (app : Row_append_d M α t a x p)
    (early : Determined_d pairs F K b S a)
    (last : ∃ s, M.mem s S ∧ Known_d M B R b a x s) :
    Determined_d pairs F K b S p := by
  have cut := append_cut Z row app
  intro i y iy
  rcases (row_append_entry_l M app i y).mp iy with old | ⟨_, rfl, rfl⟩
  · obtain_dep ⟨s, hs, key⟩ := early i y old
    exact ⟨s, hs, (assigned_cut Z cut (ord.transitive.memberSubset (row.domain i y old))).mp key⟩
  · obtain_dep ⟨s, hs, key⟩ := last
    exact ⟨s, hs, B, R, a, hb, hr, cut, key⟩

theoremₛ append_marked (ord : M.IsOrdinal α) (hb : ent α B F) (hr : ent α R K)
    (row : Row_d M α a) (app : Row_append_d M α t a x p)
    (early : Marked_d pairs F K b S E c a)
    (last : x ≠ t → ∃ s, M.mem s S ∧ Known_d M B R b a x s ∧ Answer_d M E c α s) :
    Marked_d pairs F K b S E c p := by
  have cut := append_cut Z row app
  intro i y iy
  rcases (row_append_entry_l M app i y).mp iy with old | ⟨ne, rfl, rfl⟩
  · obtain_dep ⟨s, hs, key, ans⟩ := early i y old
    exact ⟨s, hs, (assigned_cut Z cut (ord.transitive.memberSubset (row.domain i y old))).mp key, ans⟩
  · obtain_dep ⟨s, hs, key, ans⟩ := last ne
    exact ⟨s, hs, ⟨B, R, a, hb, hr, cut, key⟩, ans⟩

end Centered
end InfinitaryCombinatorics.CountableSupport
