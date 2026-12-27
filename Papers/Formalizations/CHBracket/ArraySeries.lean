import Formalizations.CHBracket.ArrayDuties

/-!
# Internal initial segments of a reading tree

Each row stores the finite schedule and the current array as a pair.
Its links record both the decisions of earlier levels and the support
requests made since those levels.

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
open Independent
variable {d Q : S.Domain}

set_predicate Row_d / arrayRow_m (k B R L Q α E H p n z) in S :=
  ⟪∃ J F, kpair0_sat_l(z,J,F) ∧ arrayLayer_sat_l(k,B,R,L,Q,α,E,H,n,J,F) ∧
    (Formula.satisfies_isEmpty_iff(n) → ∀ x q, rd_entry0_sat_l(x,q,F) →
      Formula.satisfies_extensionalEq_iff_eq(q,p))⟫

set_predicate Link_d / arrayLink_m (k B R L M α E U D n m z y) in S :=
  ⟪∀ J F K G, kpair0_sat_l(z,J,F) → kpair0_sat_l(y,K,G) →
    arrayFollows_sat_l(k,B,R,L,M,n,J,F,K,G) ∧ arrayRoute_sat_l(α,E,U,D,n,J,F,m,K)⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Continue_d / arrayContinue_m (k B R L Q α E M H p U D T y) in S using I :=
  ⟪∃ m, Formula.satisfies_isDomain_iff(m,T) ∧ Row_d(k,B,R,L,Q,α,E,H,p,m,y) ∧
    ∀ n z, entry_sat_l(n,z,T) → Link_d(k,B,R,L,M,α,E,U,D,n,m,z,y)⟫

abbrev Row (τ : TailSystem π) (g₀ : Grades π w) (H p n z) :=
  Row_d (S := S) π.k π.B π.R π.L τ.Q τ.α g₀.E H p n z

abbrev Link (τ : TailSystem π) (g₀ : Grades π w) (U D n m z y) :=
  Link_d (S := S) π.k π.B π.R π.L g₀.M τ.α g₀.E U D n m z y

structure Series (τ : TailSystem π) (g₀ : Grades π w) (H p U D m T : S.Domain) : Prop where
  fn : S.IsSetFunction (pairing π.z) T
  dom : S.IsDomainOf (pairing π.z) m T
  row : ∀ n z, Rd_entry_d n z T → Row τ g₀ H p n z
  link : ∀ n j z y, S.mem n j → Rd_entry_d n z T → Rd_entry_d j y T → Link τ g₀ U D n j z y

set_predicate At_d / arrayAt_m (T n J F) in S :=
  ⟪∃ z, rd_entry0_sat_l(n,z,T) ∧ kpair0_sat_l(z,J,F)⟫

namespace Series
variable (v₀ : Series τ g₀ H p U D m T)
include v₀

theorem index (b : At_d (S := S) T n J F) : S.mem n m := by
  obtain ⟨_,e,_⟩ := b
  exact (v₀.dom _).mpr ⟨_,e⟩

theorem get (a : S.mem n m) : ∃ J F, At_d (S := S) T n J F := by
  obtain ⟨z,e⟩ := (v₀.dom _).mp a
  obtain ⟨J,F,c,_⟩ := v₀.row _ _ e
  exact ⟨J,F,z,e,c⟩

theorem eq (a : At_d (S := S) T n J F) (b : At_d (S := S) T n K G) : J = K ∧ F = G := by
  obtain ⟨_,e,r⟩ := a
  obtain ⟨_,l,t⟩ := b
  obtain rfl := v₀.fn.2 _ _ _ e l
  exact kpair_injective_l _ r t

theorem layer (a : At_d (S := S) T n J F) : Layer τ g₀ H n J F := by
  obtain ⟨_,e,r⟩ := a
  obtain ⟨_,_,t,h,_⟩ := v₀.row _ _ e
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ r t
  exact h

theorem base (a : At_d (S := S) T n J F) (o : ∀ z, ¬ S.mem z n) (l : Rd_entry_d x q F) :
    q = p := by
  obtain ⟨_,e,r⟩ := a
  obtain ⟨_,_,t,_,h⟩ := v₀.row _ _ e
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ r t
  exact h o _ _ l

theorem between (a : At_d (S := S) T n J F) (b : At_d (S := S) T j K G) (nj : S.mem n j) :
    Follows g₀ n J F K G ∧ Route τ g₀ U D n J F j K := by
  obtain ⟨_,e,r⟩ := a
  obtain ⟨_,l,t⟩ := b
  exact v₀.link _ _ _ _ nj e l _ _ _ _ r t

end Series
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
