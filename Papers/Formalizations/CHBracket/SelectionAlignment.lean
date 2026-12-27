import Formalizations.CHBracket.MixedConfigurations

/-!
# Aligning histories and full representatives

Agreement through an axis is enough to make a common choice at
that axis. Truncation and transport preserve the required comparisons.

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

theorem near_of (t : Trunc_d (S := S) l x y) : Near_d (S := S) l x y :=
  fun _ m => (trunc_on t m).symm

theorem near_symm (a : Near_d (S := S) l x y) : Near_d (S := S) l y x :=
  fun _ m => (a _ m).symm

theorem near_trans (a : Near_d (S := S) l x y) (b : Near_d (S := S) l y z) :
    Near_d (S := S) l x z := fun _ m => (a _ m).trans (b _ m)

theorem near_trunc (a : Near_d (S := S) l x y) (t : Trunc_d (S := S) l x u) :
    Trunc_d (S := S) l y u := by
  intro r
  exact (t _).trans ⟨fun h => ⟨(a _ h.2).mp h.1,h.2⟩,fun h => ⟨(a _ h.2).mpr h.1,h.2⟩⟩

theorem near_union (a : Near_d (S := S) l x y) (b : Near_d (S := S) l u v)
    (t : Union_d (S := S) s x u) (z' : Union_d (S := S) t' y v) :
    Near_d (S := S) l s t' :=
  fun _ m => (t _).trans ((or_congr (a _ m) (b _ m)).trans (z' _).symm)

theorem union_unique (Z : S.Models ZFC) (a : Union_d (S := S) s x y)
    (b : Union_d (S := S) t x y) : s = t :=
  Z.1.eq_of_same_members _ _ fun _ => (a _).trans (b _).symm

theorem agree_cut (a : Agree_d (S := S) D i x y) (p : Trunc_d (S := S) n x u)
    (q : Trunc_d (S := S) n y v) : Agree_d (S := S) D i u v :=
  fun _ m _ e => (p _).trans ((and_congr_left' (a _ m _ e)).trans (q _).symm)

theorem equal_cut (a : EqualAt_d (S := S) D i x y) (p : Trunc_d (S := S) n x u)
    (q : Trunc_d (S := S) n y v) : EqualAt_d (S := S) D i u v :=
  fun _ e => (p _).trans ((and_congr_left' (a _ e)).trans (q _).symm)

theorem aligned_through (Z : S.Models ZFC) (jk : S.mem j k) (sc : S.SuccessorOf j i)
    (a : Aligned_d (S := S) k D K G) (e : Rd_entry_d x u G) (f : Rd_entry_d y v G)
    (t : Through_d (S := S) D i x y) : Through_d (S := S) K i u v := by
  have g : Agree_d (S := S) D j x y := by
    intro r m
    rcases succ_mem Z sc m with h|rfl
    · exact t.1 _ h
    exact t.2
  have h := a _ _ _ _ e f _ jk g
  exact ⟨fun _ m => h _ (succ_sub sc _ m),h _ sc.predecessor_mem⟩

theorem before_transport (a : Before_d (S := S) K i x y)
    (p : EqualAt_d (S := S) K i x u) (q : EqualAt_d (S := S) K i y v) :
    Before_d (S := S) K i u v := by
  obtain ⟨r,e,b,c,g⟩ := a
  exact ⟨r,e,fun h => b ((p _ e).mpr h),(q _ e).mp c,
    fun _ m f => (p _ f).symm.trans ((g _ m f).trans (q _ f))⟩

theorem history_range (Z : S.Models ZFC) (hw : S.IsOmega w)
    (hn : S.mem n w) (pow : S.IsPowerSetOf X n) (f : Fn0_d X H G) :
    ∃ Y, Finite_d (pairing Z) w Y ∧ S.MemberSubset Y H ∧
      ∀ x u, Rd_entry_d x u G → S.mem u Y := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  have fin := ZF.finite_power_l zf' (pairing Z) hw
    ⟨n,hn,ZF.exists_inclusionInjection zf' _ (fun _ e => e)⟩ pow
  obtainₛ Y,r := ⟪y ∈ H | ∃ x ∈ X, rd_entry0_sat_l(x,y,G)⟫
  have hit : ∀ x u, Rd_entry_d x u G → S.mem u Y :=
    fun _ _ e => (r _).mpr ⟨(coords Z f e).2,_,(coords Z f e).1,e⟩
  have fn := fn0_function_l kp' (retarget Z f hit)
  exact ⟨Y,ZF.finite_image_l _ zf' hw fin fn (fun _ m => ((r _).mp m).2),
    fun _ m => ((r _).mp m).1,hit⟩

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
