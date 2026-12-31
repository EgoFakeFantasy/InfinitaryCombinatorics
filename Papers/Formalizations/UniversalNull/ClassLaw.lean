import Formalizations.UniversalNull.ClassPayoff
import Formalizations.UniversalNull.ConditionalName

/-! A probability on the full completion of Q, pulled back along the
quotient classes, satisfies the law needed for integration. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Average Forest
namespace Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

variable (base : Algebra_d pairs A R o) (locus : Locus_d pairs A R o U Q)
    (res : Restricted_d M Q R V) (reg : Regular_d M Q V C S z)
    (alg : BooleanZF.Cba_d pairs C S z)
variable {Γ : M.Domain}

include reg in
theoremₛ class_full (cl : Class_d M U Q x X) (xc : M.mem X C)
    (full : ∀ W, M.mem W U → M.mem x W) : ∀ Y, M.mem Y C → ent Y X S := by
  intro Y yc
  exact (reg.2.2 _ _).mpr ⟨yc,xc,fun q qy =>
    (cl q).mpr ⟨(((reg.1 _).mp yc).1 q qy).1,fun W wu _ => full W wu⟩⟩

include Z locus reg in
theoremₛ class_empty (cl : Class_d M U Q x X) (empty : ∀ W, M.mem W U → ¬ M.mem x W) :
    X = z := by
  apply Z.1.eq_of_same_members
  intro q
  refine ⟨fun h => ?_,fun h => (reg.2.1 q h).elim⟩
  obtain ⟨hq,all⟩ := (cl q).mp h
  obtain ⟨W,wu,qw⟩ := (locus.2 q).mp hq
  exact (empty W wu (all W wu qw)).elim

include base locus res reg alg in
theoremₛ class_law (pr : Probability_d pairs w C S z g)
    (ext : ∀ W, M.mem W U → ∀ Y y, ent Y y L →
      (M.mem y W ↔ ∃ p, M.mem p Γ ∧ M.mem p Y))
    (accept : ∀ x, M.mem x A → (∃ p, M.mem p Γ ∧ Supports_d M A R B L x p) → M.mem x Q) :
    ∃ t, Conditional_d pairs t Γ L o R A B w ∧
      ∀ x X r, M.mem x A → Class_d M U Q x X → (Payoff_d pairs w t x r ↔ ent X r g) := by
  obtain ⟨f,ff,read⟩ := class_map Z base locus res reg
  obtain ⟨t,get,put⟩ := code_classes Z ff pr
  obtain ⟨P,_,gg⟩ := pr.1
  refine ⟨t,⟨⟨?_,?_,?_⟩,?_⟩,fun x X r hx cl =>
    ⟨put x X r ((read _ _).mpr ⟨hx,cl⟩),get x X r ((read _ _).mpr ⟨hx,cl⟩)⟩⟩
  · intro x hx
    obtain ⟨X,xc,xx⟩ := ff.2.2 x hx
    obtain ⟨r,_,xr⟩ := gg.2.2 _ xc
    exact ⟨r,get _ _ _ xx xr⟩
  · intro x hx r h
    obtain ⟨X,xc,xx⟩ := ff.2.2 x hx
    have cl := ((read _ _).mp xx).2
    obtain ⟨_,zero,one,_⟩ := pr.2.1 _ _ (put _ _ _ xx h)
    refine ⟨fun eq => zero (class_zero Z locus reg (eq ▸ cl)),?_,?_⟩
    · intro top
      apply one
      refine class_full reg cl xc ?_
      intro W wu
      have st := locus.1 _ wu
      obtain ⟨y,yw⟩ := st.1.2.2.1
      exact st.2.1 _ yw x hx (top _ (st.1.1 _ yw))
    intro Y yx n k nk
    exact ⟨fun hit => one (class_full reg cl xc (fun W wu =>
      (ext W wu Y x yx).mpr hit)) _ _ nk,
      fun miss => zero (class_empty Z locus reg cl (fun W wu xw =>
        miss ((ext W wu Y x yx).mp xw))) _ _ nk⟩
  · intro x hx y hy a r s d dis join hr hs hd
    obtain ⟨X,xc,xx⟩ := ff.2.2 x hx
    obtain ⟨Y,yc,yy⟩ := ff.2.2 y hy
    obtain ⟨D,dc,ad⟩ := ff.2.2 a join.1
    have cx := ((read _ _).mp xx).2
    have cy := ((read _ _).mp yy).2
    exact pr.2.2 X Y D r s d (put _ _ _ xx hr) (put _ _ _ yy hs) (put _ _ _ ad hd)
      (class_disjoint Z locus reg alg hx hy dis xc yc cx cy)
      (class_join Z base locus res reg hx hy join xc yc dc cx cy ((read _ _).mp ad).2)
  intro x hx r h yes
  obtain ⟨X,xc,xx⟩ := ff.2.2 x hx
  exact (pr.2.1 _ _ (put _ _ _ xx h)).2.2.2
    (class_positive reg ((read _ _).mp xx).2 (accept x hx yes))

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
