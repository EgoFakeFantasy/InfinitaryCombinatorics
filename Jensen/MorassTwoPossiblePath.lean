import MorassTwoIncidenceRead

/-! # Individual paths and simultaneous realization

Each member of the starting family can have its own projection, old
diagram and upper stages. All paths with one code can be read in the
very same induced diagram, chosen from a single member of the family.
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

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate PossiblePath_d / morassTwoPossiblePath_m (κ θ p) in M using I :=
  ⟪∃ D U V L R E A, OpenProjection_d(κ,θ,D,U,V,L) ∧
    InducedLimit_d(D,U,V,κ,θ,R,E,A) ∧ Path_d(E,θ,p)⟫

set_predicate PathAtCode_d / morassTwoPathAtCode_m (κ θ J r s t C p) in M using I :=
  ⟪∃ D U V L R E A, OpenProjection_d(κ,θ,D,U,V,L) ∧
    InducedLimit_d(D,U,V,κ,θ,R,E,A) ∧ Path_d(E,θ,p) ∧ IncidenceCode_d(κ,J,r,s,t,D,U,V,C)⟫

set_predicate Simultaneous_d / morassTwoSimultaneous_m (κ θ Q) in M using I :=
  ⟪∃ D U V L R E A, OpenProjection_d(κ,θ,D,U,V,L) ∧
    InducedLimit_d(D,U,V,κ,θ,R,E,A) ∧ LargeAtlas_d(κ,θ,E,U,A,Q)⟫

end

theoremₛ PossiblePath_d.code (h : PossiblePath_d (pairs Z) κ θ p)
    (ps : M.IsPowerSetOf P κ) (J r s t : M.Domain) :
    ∃ C, M.mem C P ∧ PathAtCode_d (pairs Z) κ θ J r s t C p := by
  obtain ⟨D,U,V,L,R,E,A,c,l,m⟩ := h
  obtain ⟨C,v⟩ := incidence_code Z κ J r s t D U V
  exact ⟨C,(ps _).mpr (fun _ m => ((v _).mp m).1),D,U,V,L,R,E,A,c,l,m,v⟩

theoremₛ PathAtCode_d.read (p₀ : PathAtCode_d (pairs Z) κ θ J r s t C p)
    (base : Base Z ω κ) (idx : Tags Z κ J r s t)
    (dst : AtTop Z κ θ D U V L) (inc : IncidenceCode_d κ J r s t D U V C)
    (h : InducedLimit_d D U V κ θ R E A) : Path_d E θ p := by
  obtain ⟨D',U',V',L',R',E',_,src,l,m,v⟩ := p₀
  have same := idx.match_steps v inc ((openProjection_iff Z).mp src) dst
  exact same.lift_path (R := R') (R' := R) (E := E') ⟨⟨same.src.toLimitProjection,l.1⟩,l.2.1⟩
    ⟨⟨dst.toLimitProjection,h.1⟩,h.2.1⟩ base m

theoremₛ AtTop.atlas_for_paths (ctx : AtTop Z κ θ D U V L) (base : Base Z ω κ)
    (h : InducedLimit_d D U V κ θ R E A) (all : ∀ p, M.mem p Q → Path_d E θ p)
    (large : ¬ M.CardinalLessOrEqual (pairs Z) Q θ) :
    LargeAtlas_d (pairs Z) κ θ E U A Q := by
  have c : PanelLimit Z D κ U V κ L θ R E := ⟨⟨ctx.toLimitProjection,h.1⟩,h.2.1⟩
  have copy := c.copies ctx.cofinal
  have st : Stage Z E κ := c.old_stage base.ord fun _ => ⟨ctx.cofinal.2 _,fun e => c.old_bound e⟩
  exact ⟨st.diag,fun _ jk _ _ e => ctx.lowRows _ jk _ _ ((copy _ jk _ _).mp e),
    c.rows,⟨h.2.2.2.2.1,ctx.bound,ctx.light⟩,all,large⟩

theoremₛ Tags.realize (idx : Tags Z κ J r s t) (base : Base Z ω κ)
    (each : ∀ p, M.mem p Q → PathAtCode_d (pairs Z) κ θ J r s t C p)
    (large : ¬ M.CardinalLessOrEqual (pairs Z) Q θ) :
    Simultaneous_d (pairs Z) κ θ Q := by
  obtain ⟨_,m⟩ := large_nonempty Z large
  obtain ⟨D,U,V,L,R,E,A,src,h,_,inc⟩ := each _ m
  have ctx := (openProjection_iff Z).mp src
  exact ⟨D,U,V,L,R,E,A,src,h,ctx.atlas_for_paths base h
    (fun _ n => (each _ n).read base idx ctx inc h) large⟩

theoremₛ Simultaneous_d.each (h : Simultaneous_d (pairs Z) κ θ Q) (m : M.mem p Q) :
    PossiblePath_d (pairs Z) κ θ p := by
  obtain ⟨_,_,_,_,_,_,_,a,b,c⟩ := h
  exact ⟨_,_,_,_,_,_,_,a,b,c.2.2.2.2.1 _ m⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
