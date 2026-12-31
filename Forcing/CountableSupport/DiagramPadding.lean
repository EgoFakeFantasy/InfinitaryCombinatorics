import ConeSystems
import CategoryMembership

/-! Extend relations to full power sets without changing their Tukey type. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
open YesMetaZFC.SetTheory.Internal
variable {w A B D E F G H I J L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "prod" => M.IsCartesianProduct pairs
open InternalRelation

variable (M : Structure.{u}) in
set_predicate Fixes_d / fixes_m (A x y) in M :=
  ⟪x ∈ A → Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

theoremₛ retract {P₀ : M.Domain → Prop} (X : M.Domain)
    (ok : ∀ x, M.mem x A ↔ P₀ x) (base : ∃ x, P₀ x) :
    ∃ g, Maps pairs (fun x => M.mem x X) P₀ g ∧ ∀ x y, ent x y g → P₀ x → x = y := by
  let ρ := (Definable.nilEnv A).push A
  let φ : BinarySchema 1 := { code := closedₛ fixes_m (.bound 2) (.bound 1) .newest }
  have rel x y : φ.denote ρ x y ↔ Fixes_d M A x y :=
    readₛ fixes_sat_l M Z.1 ((ρ.push x).push y) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,map,law⟩ := WidthCoding.select_map Z φ ρ (X := X) (fun _ => Iff.rfl)
    ok rel (by
      intro x _
      by_cases h : M.mem x A
      · exact ⟨x,(ok x).mp h,fun _ => rfl⟩
      obtain ⟨z,hz⟩ := base
      exact ⟨z,hz,fun hx => (h hx).elim⟩)
  exact ⟨g,map,fun x y xy hx => law x y xy ((ok x).mpr hx)⟩

/-- The codes on all subsets and the genuine relation have
internal reductions both ways. The projections use fixed valid
defaults, so that invalid inputs never determine either minimum. -/
theoremₛ padding {S₀ : InternalRelation M}
    (left : ∀ x, M.mem x A ↔ S₀.left x) (right : ∀ y, M.mem y B ↔ S₀.right y)
    (x₀ : ∃ x, S₀.left x) (y₀ : ∃ y, S₀.right y)
    (l : ∀ x, S₀.left x → M.mem x X) (r : ∀ y, S₀.right y → M.mem y Y)
    (edge : ∀ x, M.mem x X → ∀ y, M.mem y Y →
      (ent x y T ↔ (S₀.left x → S₀.right y ∧ S₀.holds x y))) :
    (Cones.system M X Y T).Reduces S₀ pairs ∧ S₀.Reduces (Cones.system M X Y T) pairs := by
  obtain_dep ⟨f,ff,fixed⟩ := retract Z X left x₀
  obtain_dep ⟨g,gg,fixed'⟩ := retract Z Y right y₀
  obtain_dep ⟨a,fa,same⟩ := BaireCategory.identity_map Z left
  obtain_dep ⟨b,fb,same'⟩ := BaireCategory.identity_map Z right
  constructor
  · refine ⟨f,b,ff,⟨fb.1,?_⟩,?_⟩
    · intro y hy
      obtain_dep ⟨v,hv,yv⟩ := fb.2 y hy
      exact ⟨v,r v hv,yv⟩
    intro x u y v hx hy xu yv ok
    have eq := same' y v yv
    subst v
    exact (edge x hx y (r y hy)).mpr (fun a => ⟨hy,(fixed x u xu a).symm ▸ ok⟩)
  refine ⟨a,g,⟨fa.1,?_⟩,gg,?_⟩
  · intro x hx
    obtain_dep ⟨u,hu,xu⟩ := fa.2 x hx
    exact ⟨u,l u hu,xu⟩
  intro x u y v hx hy xu yv ok
  have eq := same x u xu
  subst u
  obtain ⟨valid,hit⟩ := (edge x (l x hx) y hy).mp ok hx
  exact fixed' y v yv valid ▸ hit

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
