import Formalizations.CHBracket.SelectionFibres

/-!
# Uniform choices indexed by fibres

Collection bounds the answers before Choice is applied. Equal
fibres consequently get the same ordered pair of graphs.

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

namespace Selection
variable {o L' c' d' h₁ σ σ' μ ν ξ ζ ρ β' γ' δ' X₁ X₃ E₀ E₁ Q₁ Y₃ A₁ k₀ s₀ : S.Domain}

theorem select_graph (Z : S.Models ZFC) {p : ℕ} (φ : BinarySchema p) (ρ : Env S p)
    {L : S.Domain → S.Domain → Prop} (read : ∀ x y, φ.denote ρ x y ↔ L x y)
    (h : ∀ x, S.mem x X → ∃ y, L x y) :
    ∃ Y F, Fn0_d X Y F ∧ ∀ x y, Rd_entry_d x y F → L x y := by
  have zf' := ZFC.models_zf_l Z
  obtain ⟨Y,v⟩ := ZF.collection_exists_d zf' φ ρ X (by
    intro x m
    obtain ⟨y,b⟩ := h _ m
    exact ⟨y,(read _ _).mpr b⟩)
  obtain ⟨F,f,g⟩ := ZFC.uniformize_formula_l (pairing Z) Z φ ρ v
  exact ⟨Y,F,fn0_of_function_l (ZF.modelsKP zf') f,fun _ _ e => (read _ _).mp (g _ _ e)⟩

structure Choices (X k D K i l H G R : S.Domain) : Prop where
  get : ∀ {x U}, S.mem x X → Fibre_d (S := S) X D i x U →
    ∃ z, Rd_entry_d U z R ∧ Double_d (S := S) k D K i l H G U z
  unique : ∀ {U z z'}, Rd_entry_d U z R → Rd_entry_d U z' R → z = z'

theorem choose_copies (Z : S.Models ZFC) (ow : S.IsOrdinal w) (f : Fn0_d w k K)
    (v₀ : Rich (S := S) w k α D K B H)
    (hn : S.mem n w) (hl : S.mem l w) (ai : S.mem α i) (e : Rd_entry_d r i K)
    (jk : S.mem j k) (sc : S.SuccessorOf j i)
    (pow : S.IsPowerSetOf X n) (fn : Fn0_d X H G) (a : Aligned_d (S := S) k D K G) :
    ∃ R, Choices (S := S) X k D K i l H G R := by
  have zf' := ZFC.models_zf_l Z
  obtainₛ V,v := ⟪𝒫(X)⟫
  obtainₛ W,g := ⟪U ∈ V | ∃ x ∈ X, selectionFibre_sat_l(X,D,i,x,U)⟫
  let ρ := (((((((Definable.nilEnv k).push k).push D).push K).push i).push l).push H).push G
  let φ : BinarySchema 7 := {
    code := closedₛ selectionDouble_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read U z : φ.denote ρ U z ↔ Double_d (S := S) k D K i l H G U z :=
    readₛ selectionDouble_sat_l Z.1 ((ρ.push U).push z) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨Y,R,t,b⟩ := select_graph Z φ ρ read (X := W) (by
    intro U m
    obtain ⟨_,x,hx,l'⟩ := (g _).mp m
    exact oriented_copies Z ow f v₀ hn hl ai e jk sc pow fn a hx l')
  refine ⟨R,?_,fun h u => fixed Z t h u⟩
  intro x U m u
  have hw : S.mem U W :=
    (g _).mpr ⟨(v _).mpr (fun _ j => ((u _).mp j).1),x,m,u⟩
  obtain ⟨z,_,j⟩ := t.2.1 _ hw
  exact ⟨z,j,b _ _ j⟩

set_predicate Pick_d / selectionPick_m (n X D i R t y) in S :=
  ⟪∃ x U z F J, historyTrunc_sat_l(n,t,x) ∧ selectionFibre_sat_l(X,D,i,x,U) ∧
    rd_entry0_sat_l(U,z,R) ∧ kpair0_sat_l(z,F,J) ∧
    (¬ n ∈ t → rd_entry0_sat_l(x,y,F)) ∧ (n ∈ t → rd_entry0_sat_l(x,y,J))⟫

theorem Choices.pick (Z : S.Models ZFC) (c : Choices (S := S) X k D K i l H G R)
    (p : Trunc_d (S := S) n t x) (b : Fibre_d (S := S) X D i x U)
    (e : Rd_entry_d U z R) (g : KPair_d S z F J)
    (d : Pick_d (S := S) n X D i R t y) :
    (¬ S.mem n t → Rd_entry_d x y F) ∧ (S.mem n t → Rd_entry_d x y J) := by
  obtain ⟨_,_,_,_,_,p',b',e',g',r⟩ := d
  obtain rfl := prefix_unique Z p p'
  obtain rfl := fibre_eq Z b b' (same_through _ _ _)
  obtain rfl := c.unique e e'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ g g'
  exact r

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
