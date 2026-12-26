import MorassCount

/-! # Smallness of all transition families below the last row

At a successor, at most two arrows share a first leg. At a limit use
the image-cut bound. The proof works without assuming a power bound
on functions between two small ordinals.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

theoremₛ Product_d.unique (r : Product_d f g h) (Z : M.Models ZF)
    (s : Product_d f g t) (p : Arrow_d u v f) (q : Arrow_d v w g)
    (a : Arrow_d u w h) (b : Arrow_d u w t) : h = t := by
  apply a.ext Z b
  intro x y z xy xz
  obtain ⟨m,xm,my⟩ := r.read p q a xy
  exact b.eq (s _ _ _ xm my) xz

set_predicate First_d / firstLeg_m (k A p g) in M :=
  ⟪∃ t, rd_entry0_sat_l(k,t,A) ∧ Product_d(p,t,g)⟫

theoremₛ Counting.successor (ctx : Counting Z ω κ D h j w A i u C)
    (s : M.SuccessorOf j k) (fib : Fibre_d A i F) : Few_d (pairs Z) κ F := by
  have kj := s.predecessor_mem
  have kh := ctx.ord.transitive _ ctx.jh _ kj
  obtain ⟨v,B,b⟩ := ctx.diagram.1.cell kh
  obtain ⟨f,t,kf,_,kt,_,cases⟩ := ctx.row.fork s b
  have hw := ctx.base.hw
  rcases pred_cases Z s ctx.ij with rfl|ik
  · exact ctx.base.finite (((tiny_single Z hw f).union hw (tiny_single Z hw t)).finite
      (fun x m => cases x ((fib x).mp m)))
  obtain ⟨P,r,small⟩ := ctx.small _ kj _ _ b _ ik
  let ρ : Env M 2 := (⟨fun _ => k,fun _ => k⟩ : Env M 1) |>.push A
  let φ : BinarySchema 2 := {code := closedₛ firstLeg_m (.bound 3) (.bound 2) (.bound 1) .newest}
  have read p g : φ.denote ρ p g ↔ First_d k A p g :=
    readₛ firstLeg_sat_l Z.1 ..
  apply ctx.base.cover φ ρ small
  · intro p mp X cut
    have a := (ctx.diagram.row kh b).map ik ctx.src ((r p).mp mp)
    have one l (kl : Rd_entry_d k l A) :
        Tiny Z ω (fun g => Rd_entry_d i g A ∧ Product_d p l g) := by
      apply tiny_one Z hw
      rintro x y ⟨mx,px⟩ ⟨my,py⟩
      exact px.unique Z py a (ctx.row.map kj b kl) (ctx.row.map ctx.ij ctx.src mx)
        (ctx.row.map ctx.ij ctx.src my)
    apply ctx.base.finite
    apply ((one _ kf).union hw (one _ kt)).finite
    intro g gx
    obtain ⟨gf,m⟩ := (cut g).mp gx
    obtain ⟨l,kl,d⟩ := (read _ _).mp m
    rcases cases l kl with rfl|rfl
    · exact .inl ⟨(fib _).mp gf,d⟩
    exact .inr ⟨(fib _).mp gf,d⟩
  intro g gf
  obtain ⟨p,l,ip,kl,e⟩ := (ctx.row.triangle ik kj b).2 g ((fib _).mp gf)
  exact ⟨p,(r _).mpr ip,(read _ _).mpr ⟨l,kl,e⟩⟩

/-- The counting argument also applies to a short initial diagram.
This is needed before we can attach the next upper row. -/
theoremₛ Diagram_d.light_on (d : Diagram_d D h) (base : Base Z ω κ) (o : M.IsOrdinal h)
    (on' : M.IsOrdinal n) (sub : M.MemberSubset n h) (bound : M.MemberSubset n κ)
    (width : ∀ j, M.mem j n → ∀ w A, Cell_d D j w A → M.mem w κ)
    (jk : M.mem j n) : Light_d (pairs Z) κ D j := by
  let I := pairs Z
  obtainₛ X, read := ⟪a ∈ n | ¬ Light_d(κ,D,a)⟫ using I
  apply Classical.byContradiction
  intro fail
  obtain ⟨a,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨j,(read _).mpr ⟨jk,fail⟩⟩
  obtain ⟨an',bad⟩ := (read _).mp m
  apply bad
  intro v B b i ia
  have ah := sub _ an'
  have ak := bound _ an'
  obtain ⟨u,C,c⟩ := d.1.cell (o.transitive _ ah _ ia)
  obtain ⟨F,fib⟩ := fibre_ex Z B i
  have ctx : Counting Z ω κ D h a v B i u C :=
    ⟨base,d,o,ah,ia,ak,width _ an' _ _ b,b,c,fun l la =>
      Classical.byContradiction fun n => min _ ((read _).mpr
        ⟨on'.transitive _ an' _ la,n⟩) la⟩
  refine ⟨F,fib,?_⟩
  rcases limit_or_next Z (base.ord.mem ak) ia with l|⟨k,s⟩
  · exact ctx.limit l fib
  exact ctx.successor s fib

theoremₛ Diagram_d.light (d : Diagram_d D h) (base : Base Z ω κ) (o : M.IsOrdinal h)
    (sub : M.MemberSubset κ h)
    (width : ∀ j, M.mem j κ → ∀ w A, Cell_d D j w A → M.mem w κ)
    (jk : M.mem j κ) : Light_d (pairs Z) κ D j :=
  d.light_on base o base.ord sub (fun _ e => e) width jk

/-- P1 follows from the map axioms, the width bound and regularity. -/
theoremₛ Diagram_d.simplified (d : Diagram_d D h) (base : Base Z ω κ)
    (s : M.SuccessorOf h κ)
    (width : ∀ j, M.mem j κ → ∀ w A, Cell_d D j w A → M.mem w κ)
    (last : Cell_d D κ θ A) : Simplified_d (pairs Z) κ θ D := by
  have o := KP.successor_isOrdinal (ZF.modelsKP Z) base.ord s
  refine ⟨⟨h,s,d⟩,fun j jk w B c => ⟨width _ jk _ _ c,?_⟩,A,last⟩
  intro i ij
  obtain ⟨F,fib,size⟩ :=
    d.light base o (o.transitive _ s.predecessor_mem) width jk _ _ c _ ij
  exact ⟨F,fib,size.strict base.reg.isCardinal⟩

end InfinitaryCombinatorics.Jensen.Morass
