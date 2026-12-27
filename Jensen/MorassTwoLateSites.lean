import MorassTwoAnchorLaw

/-! # Fresh horizontal gaps at successive sites

In addition to a gap of the composite, keep the specific
factor after the image of every earlier proper level. This
distinguishes a new omission from a gap inherited from the past.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate LateStep_d / morassTwoLateStep_m (B a r P h F V k y w g) in M :=
  ⟪∀ l s, Formula.satisfies_isSuccessor_iff(h,l) → Map_d(B,l,h,s) →
    ∀ D U i x f z p, PairAt_d(P,l,D,U,i,x,f,z,p) →
    ∃ d, AnchorLeg_d(a,r,F,V,k,y,w,d) ∧ FreshGaps_d(F,V,i,x,z,k,y,w,d,s,g)⟫

set_predicate LateSites_d / morassTwoLateSites_m (B a r P) in M :=
  ⟪∀ h F V k y g w q, PairAt_d(P,h,F,V,k,y,g,w,q) → LateStep_d(B,a,r,P,h,F,V,k,y,w,g)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate NextLate_d / morassTwoNextLate_m (κ B a r P b) in M using I :=
  ⟪∃ h E V j y g w q, Formula.satisfies_isDomain_iff(h,P) ∧ PairCode_d(b,E,V,j,y,g,w,q) ∧
    PairRule_d(κ,B,B,a,P,h,E,V,j,y,g,w,q) ∧ AnchorState_d(B,a,r,h,E,V,j,y,g,w,q) ∧
      LateStep_d(B,a,r,P,h,E,V,j,y,w,g)⟫

theoremₛ LateStep_d.of_predecessor
    (plan : OrdinalPlan_d κ κ B) (hk : M.mem h κ)
    (ctx : PairRun Z κ B B P h) (pred : M.SuccessorOf h l)
    (s₀ : Map_d B l h s) (site : PairAt_d P l D U i x f z p)
    (an' : AnchorLeg_d a r F V k y w d) (cut : FreshGaps_d F V i x z k y w d s g) :
    LateStep_d B a r P h F V k y w g := by
  intro _ _ hl t _ _ _ _ _ _ _ other
  obtain rfl := pred.predecessor_eq Z.1 (ctx.seq.1.mem pred.predecessor_mem) hl
  obtain rfl := plan.unique hk s₀ t
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := site.eq other ctx.seq
  exact ⟨d,an',cut⟩

theoremₛ LateStep_d.of_limit (Z : M.Models ZF) (lim : M.IsLimitOrdinal h) :
    LateStep_d B a r P h F V k y w g := by
  intro l _ hl
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (below_limit Z lim hl.predecessor_mem hl)).elim

theoremₛ LateStep_d.of_zero (zero : ∀ t, ¬ M.mem t h) :
    LateStep_d B a r P h F V k y w g := by
  intro l _ hl
  exact (zero l hl.predecessor_mem).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
