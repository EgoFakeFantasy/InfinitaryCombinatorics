import Formalizations.CHBracket.ArrayAgreement

/-!
# Synchronized arrays of quotient conditions

Agreement below a stage is reflected by equality of the projections
to that stage. All arrays, including their refinements, are internal
sets of the model.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
open ReadingRows
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
variable {g₀ : Grades π w}
variable {I₀ P₂ p₂ r₂ a₂ b₂ c₂ j₂ X₂ m₂ x₂ y₂ z₂ : S.Domain}

namespace Arrays
variable {τ : TailSystem π}

set_predicate Sync_d / arraySync_m (k B R L Q X J F) in S :=
  ⟪fn0_sat_l(X,Q,F) ∧ ∀ i ∈ k, ∀ x p y q, rd_entry0_sat_l(x,p,F) →
    rd_entry0_sat_l(y,q,F) → arrayAgree_sat_l(J,i,x,y) →
    ∀ a, restrict_sat_l(k,B,R,L,i,p,a) → restrict_sat_l(k,B,R,L,i,q,a)⟫

set_predicate Improves_d / arrayImproves_m (R F G) in S :=
  ⟪∀ x p q, rd_entry0_sat_l(x,p,F) → rd_entry0_sat_l(x,q,G) → rd_entry0_sat_l(q,p,R)⟫

abbrev Sync (τ : TailSystem π) (X J F) :=
  Sync_d (S := S) π.k π.B π.R π.L τ.Q X J F

abbrev Improves (π : Filtration S) (F G) := Improves_d (S := S) π.R F G

theorem coords (Z : S.Models ZFC) (d : Fn0_d X Y F) (e : Rd_entry_d x y F) :
    S.mem x X ∧ S.mem y Y := by
  obtain ⟨b,t,m⟩ := e
  obtain ⟨u,k,v,l,f⟩ := d.1 _ m
  obtain ⟨rfl,rfl⟩ := (pairing Z).injective t f
  exact ⟨k,l⟩

theorem fixed (Z : S.Models ZFC) (d : Fn0_d X Y F) (e : Rd_entry_d x y F)
    (v : Rd_entry_d x z F) : y = z :=
  d.2.2 _ (coords Z d e).1 _ (coords Z d e).2 _ (coords Z d v).2 e v

theorem live (d : Sync τ X J F) (e : Rd_entry_d x y F) : S.mem y τ.Q :=
  (coords π.z d.1 e).2

theorem has (d : Sync τ X J F) (e : Rd_entry_d x y F) : π.Has y := τ.has (live d e)

theorem site (d : Sync τ X J F) (e : Rd_entry_d x y F) : S.mem x X :=
  (coords π.z d.1 e).1

theorem below (d : Sync τ X J F) (m : S.mem x X) : ∃ p, Rd_entry_d x p F := by
  obtain ⟨p,_,u⟩ := d.1.2.1 _ m
  exact ⟨p,u⟩

theorem unchanged (d : Sync τ X J F) : Improves π F F := by
  intro x p q u v
  obtain rfl := fixed π.z d.1 u v
  exact π.refl (has d u)

theorem improvements (d : Sync τ X J F) (t : Sync τ X J G) (e : Sync τ X J H)
    (a : Improves π F G) (b : Improves π G H) : Improves π F H := by
  intro x p q u v
  obtain ⟨r,m⟩ := below t (site d u)
  exact π.trans (has e v) (has t m) (has d u) (b _ _ _ m v) (a _ _ _ u m)

theorem shared (d : Sync τ X J F) (ik : S.mem i π.k)
    (xp : Rd_entry_d x p F) (yq : Rd_entry_d y q F)
    (a : Agree_d (S := S) J i x y) (c : π.Cut i p r) : π.Cut i q r :=
  d.2 _ ik _ _ _ _ xp yq a _ c

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
