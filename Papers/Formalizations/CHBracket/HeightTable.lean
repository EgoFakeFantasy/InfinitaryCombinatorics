import Formalizations.CHBracket.HeightCertificates

/-!
# A bounded recurrence for split height

Separation over a product suffices to form a table of all
attainable heights. Its zero and successor laws are bounded
formulas in the parameters of the graded filtration.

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
namespace Heights
variable {D₂ G₂ C₂ H₃ N₂ h₁ H' M₁ A₁ A₂ v₀ c₁ k' i₂ U₂ W₁ R₂ w' r₁ u₁ G' h₂ d : S.Domain}

set_predicate Row_d / heightRow_m (w B R M z) in S :=
  ⟪∃ i n p, box_sat_l(z,i,n,p,p) ∧ heightWitness_sat_l(w,B,R,M,i,n,p)⟫

set_predicate Rules_d / heightRules_m (w B R E M H) in S :=
  ⟪∀ i ∈ E, ∀ n ∈ w, ∀ p ∈ B, ((∀ x ∈ n, ¬ x ∈ n) → cell_sat_l(H,i,n,p,p)) ∧
    (∀ m ∈ w, nextIndex_sat_l(m,n) →
      (cell_sat_l(H,i,n,p,p) ↔ ∃ u ∈ B, cell_sat_l(H,i,m,u,u) ∧ heightStep_sat_l(B,R,M,i,u,p)))⟫

theorem heightStep_delta {h} (B R M i u p : Term h) :
    (heightStep_m B R M i u p).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .conj (cell_delta ..)
    (.disj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

theorem heightRules_delta {h} (w B R E M H : Term h) :
    (heightRules_m w B R E M H).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .forallMem _ <|
    .conj (.imp (.forallMem _ (.neg (.mem ..))) (cell_delta ..)) <|
    .forallMem _ <| .imp (nextIndex_delta ..) <| .iff (cell_delta ..) <|
    .existsMem _ <| .conj (cell_delta ..) (heightStep_delta ..)

theorem table (K₀ : S.Models KP) (sep : Sep_schema_d S) (ow : S.IsOrdinal w)
    (B R E M : S.Domain) : ∃ H, Rules_d (S := S) w B R E M H := by
  obtain ⟨X,a⟩ := KP.kprod_exists_l K₀ E w
  obtain ⟨Y,b⟩ := KP.kprod_exists_l K₀ B B
  obtain ⟨V,c⟩ := KP.kprod_exists_l K₀ X Y
  let ρ := ((((Definable.nilEnv w).push w).push B).push R).push M
  let φ : UnarySchema 4 := {
    code := closedₛ heightRow_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read z : φ.denote ρ z ↔ Row_d (S := S) w B R M z :=
    readₛ heightRow_sat_l K₀.1 (ρ.push z) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨H,h⟩ := sep φ ρ V
  have hit {i n p} (ei : S.mem i E) (hn : S.mem n w) (hp : S.mem p B) :
      Cell_d (S := S) H i n p p ↔ Witness_d (S := S) w B R M i n p := by
    constructor
    · rintro ⟨z,t,g⟩
      obtain ⟨_,_,_,v,u⟩ := (read _).mp ((h _).mp t).2
      obtain ⟨rfl,rfl,rfl,_⟩ := box_injective g v
      exact u
    intro d'
    obtain ⟨x,xx⟩ := (kp_pair_l K₀).total i n
    obtain ⟨y,yy⟩ := (kp_pair_l K₀).total p p
    obtain ⟨z,zz⟩ := (kp_pair_l K₀).total x y
    have e := box_of zz xx yy
    exact ⟨z,(h _).mpr ⟨(c _).mpr ⟨x,(a _).mpr ⟨_,ei,_,hn,xx⟩,y,
      (b _).mpr ⟨_,hp,_,hp,yy⟩,zz⟩,(read _).mpr ⟨i,n,p,e,d'⟩⟩,e⟩
  refine ⟨H,?_⟩
  intro i ei n hn p hp
  refine ⟨fun e => (hit ei hn hp).mpr
    (witness_zero K₀ (fun _ m => e _ m m) _ _ _ _ _ _),?_⟩
  intro m hm sc
  refine (hit ei hn hp).trans ((witness_succ K₀ ow hm hn sc hp).trans ?_)
  exact ⟨fun ⟨_,h',u,g⟩ => ⟨_,h',(hit ei hm h').mpr u,g⟩,
    fun ⟨_,h',u,g⟩ => ⟨_,h',(hit ei hm h').mp u,g⟩⟩

end Heights
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
