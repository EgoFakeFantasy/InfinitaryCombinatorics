import Formalizations.CHBracket.TestingGaps

/-!
# Recurrent tasks and the associated schedule

Every original slot and every test occur together arbitrarily
late. Consecutive positions cannot both carry tasks.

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

set_predicate Task_d / testingTask_m (R t n c) in S :=
  ⟪∃ u, kpair0_sat_l(u,n,c) ∧ rd_entry0_sat_l(t,u,R)⟫

structure Jobs (w E R : S.Domain) : Prop where
  valid : ∀ {t n c}, Task_d (S := S) R t n c → S.mem t w ∧ S.mem n w ∧ S.mem c E
  unique : ∀ {t n c m d}, Task_d (S := S) R t n c → Task_d (S := S) R t m d → n = m ∧ c = d
  gap : ∀ {t n c u m d}, Task_d (S := S) R t n c → Task_d (S := S) R u m d →
    S.SuccessorOf u t → False
  prev : ∀ {t n c}, Task_d (S := S) R t n c → ∃ r, S.mem r w ∧ S.SuccessorOf t r
  runs : ∀ {n c l}, S.mem n w → S.mem c E → S.mem l w →
    ∃ t, S.mem t w ∧ S.mem l t ∧ Task_d (S := S) R t n c

theorem jobs (Z : S.Models ZFC) (hw : S.IsOmega w)
    (small : S.CardinalLessOrEqual (pairing Z) E w) (ne : ∃ c, S.mem c E) :
    ∃ R, Jobs (S := S) w E R := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  have ow := hw.isOrdinal kp'
  obtain ⟨X,p⟩ := KP.kprod_exists_l kp' w E
  have sz := ZF.countable_product_l (pairing Z) zf' hw
    (ZF.exists_inclusionInjection zf' _ (fun _ a => a)) small p
  obtain ⟨o,_,ho⟩ := hw.1.1
  obtain ⟨c,mc⟩ := ne
  obtain ⟨z,g⟩ := (pairing Z).total o c
  obtain ⟨G,fn,runs⟩ := clock Z hw sz ⟨z,(p _).mpr ⟨_,ho,_,mc,g⟩⟩
  obtain ⟨F,f⟩ := reserve Z hw
  obtain ⟨Y,q⟩ := KP.kprod_exists_l kp' w X
  obtainₛ R,r := ⟪s ∈ Y | ∃ t u, kpair0_sat_l(s,t,u) ∧
    ∃ i, rd_entry0_sat_l(i,t,F) ∧ rd_entry0_sat_l(i,u,G)⟫
  have b : Table w X R (fun t u => ∃ i, Rd_entry_d i t F ∧ Rd_entry_d i u G) :=
    cut_table kp' q r
  have site {t n c} (a : Task_d (S := S) R t n c) : ∃ i, Rd_entry_d i t F := by
    obtain ⟨_,_,e⟩ := a
    obtain ⟨_,_,i,m,_⟩ := (b.2 _ _).mp e
    exact ⟨_,m⟩
  refine ⟨R,?_,?_,?_,?_,?_⟩
  · rintro _ _ _ ⟨_,a,e⟩
    obtain ⟨t,u,_⟩ := (b.2 _ _).mp e
    obtain ⟨_,m,_,l,j⟩ := (p _).mp u
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ a j
    exact ⟨t,m,l⟩
  · rintro _ _ _ _ _ ⟨_,a,e⟩ ⟨_,a',e'⟩
    obtain ⟨_,_,_,t,u⟩ := (b.2 _ _).mp e
    obtain ⟨_,_,_,t',u'⟩ := (b.2 _ _).mp e'
    obtain rfl := f.inject Z ow t t'
    obtain rfl := fixed Z fn u u'
    exact kpair_injective_l _ a a'
  · intro _ _ _ _ _ _ a a'
    obtain ⟨_,j⟩ := site a
    obtain ⟨_,j'⟩ := site a'
    exact f.not_adjacent Z ow j j'
  · intro _ _ _ a
    obtain ⟨_,j⟩ := site a
    exact f.previous Z hw j
  intro n c l hn hc hl
  obtain ⟨u,j⟩ := (pairing Z).total n c
  have k' := (p _).mpr ⟨_,hn,_,hc,j⟩
  obtain ⟨i,hi,li,e⟩ := runs _ k' _ hl
  obtain ⟨t,ht,a⟩ := f.fn.2.1 _ hi
  exact ⟨t,ht,(ow.mem ht).transitive _ (f.late a) _ li,u,j,(b.2 _ _).mpr ⟨ht,k',i,a,e⟩⟩

end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
