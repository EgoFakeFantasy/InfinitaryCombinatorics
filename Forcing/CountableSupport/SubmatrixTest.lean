import SubmatrixForces

/-! The ground relation on names for one formula with a fixed name parameter. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
section
variable (M : Structure.{u}) (ψ : BinarySchema 1)

set_predicate Forced_d / forced_m (D V a x y) in M using ψ :=
  ⟪force_all_anchor_sat_l[⟨ψ.code.erase,ψ.code.closed⟩] (rowₛ[y,x,a],D,V,D)⟫

set_predicate Test_d / test_m (D V a P Q T) in M using ψ :=
  ⟪∀ x ∈ P, ∀ y ∈ Q, entry_sat_l(x,y,T) ↔
    force_all_anchor_sat_l[⟨ψ.code.erase,ψ.code.closed⟩] (rowₛ[y,x,a],D,V,D)⟫
end

noncomputable def env (a x y d : M.Domain) : Env M 3 :=
  ⟨Surface.sp_cons y (Surface.sp_cons x (Surface.sp_cons a Fin.elim0)),fun _ => d⟩

include Z in
theoremₛ test (ψ : BinarySchema 1) (D V a P Q : M.Domain) :
    ∃ T, Test_d M ψ D V a P Q T := by
  obtainₛ W,un := ⟪P ∪ Q⟫
  obtainₛ T,_rel,law := ⟪x, y ∈ W | Forced_d[ψ] (D,V,a,x,y)⟫ using pairs
  exact ⟨T,fun x hx y hy => (law x y).trans
    ⟨fun h => h.2.2,fun h => ⟨(un x).mpr (.inl hx),(un y).mpr (.inr hy),h⟩⟩⟩

include Z in
theoremₛ read_forced {ψ : BinarySchema 1} :
    Forced_d M ψ D V a x y ↔
      ∀ p, M.mem p D → Forces_d M D V D ψ.code.erase (env a x y a) p :=
  change_free Z ψ.code.closed (ρ := env a x y D) (fun _ => rfl)

include Z in
theoremₛ forced_suborder (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (O : order B R B) (big : order D V D) (sub : Complete_d M B R D V)
    {ψ : BinarySchema 1} (abs : Absolute.{u} ψ.code.erase)
    (na : Name_d M B a) (nx : Name_d M B x) (ny : Name_d M B y) :
    Forced_d M ψ D V a x y ↔ Forced_d M ψ B R a x y := by
  rw [read_forced Z,read_forced Z]
  apply forced_iff Z enum surj O big sub ψ.code.closed abs
  intro t
  cases t with
  | free _ => exact na
  | bound i => exact Fin.cases ny (Fin.cases nx (Fin.cases na (fun j => Fin.elim0 j))) i

include Z in
theoremₛ restrict_test (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (O : order B R B) (big : order D V D) (sub : Complete_d M B R D V)
    {ψ : BinarySchema 1} (abs : Absolute.{u} ψ.code.erase) (na : Name_d M B a)
    (left : ∀ x, M.mem x P' → M.mem x P ∧ Name_d M B x)
    (right : ∀ y, M.mem y Q' → M.mem y Q ∧ Name_d M B y)
    (code : Test_d M ψ D V a P Q T) : Test_d M ψ B R a P' Q' T := by
  intro x hx y hy
  exact (code x (left x hx).1 y (right y hy).1).trans
    (forced_suborder Z enum surj O big sub abs na (left x hx).2 (right y hy).2)

end Submatrix
end InfinitaryCombinatorics.CountableSupport
