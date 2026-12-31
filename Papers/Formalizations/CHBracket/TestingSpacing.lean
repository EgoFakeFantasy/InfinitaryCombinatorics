import Formalizations.CHBracket.SelectionDepth

/-!
# Choosing separated positions for successive tests

Each task has arbitrarily late positions. Schedule them in order,
leaving a vacant slot immediately before each chosen position.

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

namespace Testing
open Arrays.Selection
variable {o L' c' d' h₁ σ σ' μ ν ξ ζ ρ β' γ' δ' X₁ X₃ E₀ E₁ Q₁ Y₃ A₁ k₀ s₀ : S.Domain}
variable {𝒰 𝒱 ℓ ϕ χ ι Δ₀ Ω₀ Ω₁ ι' θ' N₀ Q₂ N₁ Z₂ k₁ d₁ e₁ f₁ g₁ k' w' i₂ k₂ m₁ F₂ G₂ S₀ S₁ R₁ R₂ D₂ : S.Domain}

structure Spaced (w F : S.Domain) : Prop where
  fn : Fn0_d w w F
  late : ∀ {n x}, Rd_entry_d n x F → S.mem n x
  gap : ∀ {n m x y}, S.mem n m → Rd_entry_d n x F → Rd_entry_d m y F →
    ∃ r, S.mem r y ∧ S.mem x r

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Wait_d / testingWait_m (w R F y) in S using I :=
  ⟪∃ n, Formula.satisfies_isDomain_iff(n,F) ∧
    (y ∈ w ∧ n ∈ y ∧ rd_entry0_sat_l(n,y,R)) ∧
    ∀ j x, entry_sat_l(j,x,F) → ∃ r ∈ y, x ∈ r⟫

theorem spacing (Z : S.Models ZFC) (hw : S.IsOmega w)
    (hit : ∀ n, S.mem n w → ∀ l, S.mem l w → ∃ m, S.mem m w ∧ S.mem l m ∧ Rd_entry_d n m R) :
    ∃ F, Spaced (S := S) w F ∧ ∀ n m, Rd_entry_d n m F → Rd_entry_d n m R := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  have o := hw.isOrdinal kp'
  let I₀ := pairing Z
  let ρ := ((Definable.nilEnv w).push w).push R
  let φ : BinarySchema 2 := {
    code := closedₛ testingWait_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read F y : φ.denote ρ F y ↔ Wait_d I₀ w R F y :=
    readₛ testingWait_sat_l I₀ Z.1 ((ρ.push F).push y) (.bound 3) (.bound 2) (.bound 1) .newest
  let Q n y := S.mem y w ∧ S.mem n y ∧ Rd_entry_d n y R
  let L (_ _ x y : S.Domain) := ∃ r, S.mem r y ∧ S.mem x r
  have step : ∀ n F, S.mem n w → (S.IsSetFunction I₀ F ∧ S.IsDomainOf I₀ n F) →
      (∀ j x, Rd_entry_d j x F → Q j x) →
      ∃ y, Q n y ∧ ∀ j x, Rd_entry_d j x F → L j n x y := by
    intro n F hn v h
    have fin : Finite_d I₀ w n := ⟨n,hn,ZF.exists_inclusionInjection zf' _ (fun _ m => m)⟩
    obtain ⟨r,hr,nr,d⟩ := finite_depth Z hw hn fin (R := F) (by
      intro j hj
      obtain ⟨x,e⟩ := (v.2 _).mp hj
      exact ⟨x,(h _ _ e).1,e⟩)
    obtain ⟨y,hy,ry,b⟩ := hit n hn r hr
    refine ⟨y,⟨hy,(o.mem hy).transitive _ ry _ nr,b⟩,?_⟩
    intro j x e
    obtain ⟨x',m,g⟩ := d _ ((v.2 _).mpr ⟨_,e⟩)
    obtain rfl := v.1.2 _ _ _ e g
    exact ⟨r,ry,m⟩
  obtain ⟨F,v,u,g⟩ := Characteristics.Towers.build Z hw o Q L φ ρ read
    (fun _ _ hn v h _ => step _ _ hn v h)
  have f : S.IsSetFunctionFromTo I₀ F w w := by
    refine ⟨v.1,v.2,?_⟩
    intro n hn
    obtain ⟨m,e⟩ := (v.2 _).mp hn
    exact ⟨m,(u _ _ e).1,e⟩
  exact ⟨F,⟨fn0_of_function_l kp' f,fun e => (u _ _ e).2.1,fun m a b => g _ _ _ _ m a b⟩,
    fun _ _ e => (u _ _ e).2.2⟩

end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
