import MorassTwoPairCone

/-! # Covering a tail by consecutive physical intervals

Take the first site strictly above an arbitrary physical time.
Clock continuity excludes a nonzero limit site there. Its predecessor
and the site itself are the endpoints of the required split interval.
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

theoremₛ SiteClock.interval (ctx : SiteClock Z κ B P Γ H)
    (start : SiteAt_d P r D U t x f) (lk : M.mem t k) (kh : M.mem k H) :
    ∃ h, M.mem h Γ ∧ ∃ l, M.SuccessorOf h l ∧ ∃ E V i y g F W j z q,
      SiteAt_d P l E V i y g ∧ SiteAt_d P h F W j z q ∧ Le_d i k ∧ M.mem k j := by
  obtainₛ X, read := ⟪l ∈ Γ | BeforeSite_d(P,l,k)⟫
  obtain ⟨_,lg,u⟩ := (ctx.height _).mp kh
  obtain ⟨h,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨_,(read _).mpr ⟨lg,u⟩⟩
  obtain ⟨hg,_,_,_,_,_,q,kj⟩ := (read _).mp m
  have rh := (ctx.strict start q).mpr ((ctx.tower q).ord.transitive _ kj _ lk)
  have stop {l E V i y g} (lh : M.mem l h) (p : SiteAt_d P l E V i y g) (ki : M.mem k i) :
      False := min _ ((read _).mpr ⟨p.index ctx.seq,_,_,_,_,_,p,ki⟩) lh
  rcases Fine.ordinal_step Z (ctx.seq.1.mem hg) ⟨_,rh⟩ with ⟨l,lh,hl⟩|lim
  · obtain ⟨_,_,_,_,_,p,_⟩ := ctx.atSite _ (ctx.seq.1.transitive _ hg _ lh)
    refine ⟨h,hg,l,hl,_,_,_,_,_,_,_,_,_,_,p,q,?_,kj⟩
    rcases ctx.ord.compare_eq_l Z.1 (ctx.inside p) kh with e|u|v
    · exact .inl e
    · exact .inr u
    exact (stop lh p v).elim
  obtain ⟨_,lh,_,_,_,_,_,p,ki⟩ := (ctx.state q).2.2 lim _ kj
  exact (stop lh p ki).elim

namespace PairIndex
variable (ctx : PairIndex Z κ B C P Γ R S X Y H E N T J L W)
include ctx

theoremₛ windows (one : OrdinalPlan_d κ Λ B) (two : OrdinalPlan_d κ Λ C)
    (gl : M.mem Γ Λ) (s : SiteGraph_d R B Γ L G) (t : SiteGraph_d S C Γ W K) :
    ∃ u, M.mem u H ∧ TwinWindows_d E T H J L W G K u := by
  obtain ⟨_,rg⟩ := ctx.first.lim.2.1
  obtain ⟨_,_,_,_,_,start,_⟩ := ctx.first.atSite _ rg
  refine ⟨_,ctx.first.inside start,?_⟩
  intro k kh tk
  obtain ⟨_,_,_,hl,_,_,_,_,_,_,_,_,_,_,a,b,ik,kj⟩ := ctx.first.interval start tk kh
  obtain ⟨_,_,p⟩ := (ctx.left _ _ _ _ _ _).mp a
  obtain ⟨_,_,q⟩ := (ctx.left _ _ _ _ _ _).mp b
  have lg := p.index ctx.seq
  have ll := one.1.transitive _ gl _ lg
  obtain ⟨_,_,c⟩ := one.rows.cell ll
  obtain ⟨_,_,d⟩ := two.rows.cell ll
  obtain ⟨_,e⟩ := one.leg gl lg
  obtain ⟨_,f⟩ := two.leg gl lg
  exact ⟨_,(ctx.first.selected _).mpr ⟨_,_,_,_,_,a⟩,
    _,(ctx.first.selected _).mpr ⟨_,_,_,_,_,b⟩,ik,kj,_,_,_,_,_,_,_,_,_,_,
    (s.2 _ _ _ _ _).mpr ⟨_,_,_,_,a,c,e⟩,
    (t.2 _ _ _ _ _).mpr ⟨_,_,_,_,ctx.upper p,d,f⟩,(ctx.hit q).1,(ctx.hit q).2,
    ctx.window p q hl⟩

theoremₛ marked (one : OrdinalPlan_d κ Λ B) (two : OrdinalPlan_d κ Λ C)
    (gl : M.mem Γ Λ) (cg : Cell_d B Γ δ A) (dg : Cell_d C Γ γ F)
    (s : SiteGraph_d R B Γ L G) (t : SiteGraph_d S C Γ W K) :
    TwinMarked_d E N T H J L W G K δ γ ∧ MarksOnto_d L G δ ∧ MarksOnto_d W K γ := by
  obtain ⟨⟨u,l⟩,v,r⟩ := ctx.cones one two gl cg dg s t
  exact ⟨⟨ctx.shift one two (one.1.transitive _ gl),u,v,ctx.windows one two gl s t⟩,l,r⟩

end PairIndex

end InfinitaryCombinatorics.Jensen.MorassTwo
