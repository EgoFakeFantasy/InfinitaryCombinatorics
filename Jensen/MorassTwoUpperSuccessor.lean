import MorassTwoUpperAppend

/-! # An upper successor over a specified right branch

The lower diagram is kept fixed. At the new stage we retain the supplied
right code and realize all left branches. For each earlier source, the
cartesian product of the old fibre and the last family surjects onto
the new fibre. Thus smallness concerns the actual sets of codes.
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

private theoremₛ few_pairs (base : Base Z ω κ) (u : Few_d (pairs Z) κ E)
    (v : Few_d (pairs Z) κ R) (prod : M.IsCartesianProduct (pairs Z) P E R) :
    Few_d (pairs Z) κ P := by
  obtain ⟨_,ik,p⟩ := u
  obtain ⟨_,jk,q⟩ := v
  obtain ⟨_,mk,mi,ai,bi⟩ := ZF.common_cardinal_l (pairs Z) Z base.ord base.wk ik jk
  exact ⟨_,mk,ZF.infinite_product_l (pairs Z) Z base.hw mi
    (smaller Z p ai) (smaller Z q bi) prod⟩

namespace UpperStep
variable (ctx : UpperStep Z D N U H j a b m R W K C)
include ctx

/-- An actual surjection in the model, including when the old fibre
is empty. Uniqueness here is equality of codes. -/
theoremₛ few_earlier (base : Base Z ω κ) (small : Few_d (pairs Z) κ R)
    (old : Light_d (pairs Z) κ U j) (ij : M.mem i j)
    (src : Cell_d U i x X) (cut : ∀ f, M.mem f A ↔ Arrival_d D U j b K C R i f) :
    Few_d (pairs Z) κ A := by
  let I := pairs Z
  obtain ⟨B,last⟩ := ctx.last
  obtain ⟨E,fib,se⟩ := old _ _ last _ ij
  have leg (p) : M.mem p E ↔ Leg_d U i j p := by
    refine ⟨fun h => ⟨ij,a,B,last,(fib p).mp h⟩,?_⟩
    rintro ⟨_,_,_,cell,h⟩
    exact (fib p).mpr ((ctx.old.1.eq ctx.jH cell last).2 ▸ h)
  obtainₛ P, prod := ⟪E × R⟫ using I
  obtainₛ (point) G, fn, read := ⟪z ∈ P ↦ f ∈ A |
    ∃ p q, kpair_sat_l(z,p,q) ∧ PickProduct_d(D,K,C,x,b,p,q,f)⟫ using I
  case value =>
    intro z zp
    obtain ⟨p,pe,q,qr,h⟩ := (prod _).mp zp
    have pj := (leg _).mp pe
    obtain ⟨f,v⟩ := ctx.pick src pj qr
    refine ⟨f,(cut _).mpr ((ctx.earlier ij src).mpr ⟨p,q,pj,qr,v⟩),⟨p,q,h,v⟩,?_⟩
    rintro g ⟨u,w,s,t⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M h s
    exact v.unique t Z ctx.sel
  have onto : M.IsSetSurjectiveOnto I G P A := by
    intro f fa
    obtain ⟨p,q,pj,qr,s⟩ := (ctx.earlier ij src).mp ((cut f).mp fa)
    obtain ⟨z,h⟩ := I.total p q
    have zp := (prod z).mpr ⟨p,(leg _).mpr pj,q,qr,h⟩
    exact ⟨z,zp,(read _ _).mpr ⟨zp,p,q,h,s⟩⟩
  exact (few_pairs base se small prod).subsize (ZFC.surjection_bound_l I base.choice fn onto)

theoremₛ light (base : Base Z ω κ) (small : Few_d (pairs Z) κ R)
    (old : Light_d (pairs Z) κ U j)
    (read : ∀ i f, Rd_entry_d i f F ↔ Arrival_d D U j b K C R i f)
    (add : Append_d U H T b F) : Light_d (pairs Z) κ T H := by
  intro y B cell i ih
  obtain ⟨ey,eB⟩ := (add.2 _ _).mp cell
  subst y B
  obtain ⟨A,fib⟩ := fibre_ex Z F i
  refine ⟨A,fib,?_⟩
  rcases pred_cases Z ctx.succ ih with rfl|ij
  · exact small.sub fun f h => (UpperStep.terminal Z f).mp ((read _ _).mp ((fib f).mp h))
  obtain ⟨x,X,src⟩ := ctx.old.1.cell ih
  exact ctx.few_earlier base small old ij src (fun f => (fib f).trans (read i f))

end UpperStep

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate UpperSuccessor_d / morassTwoUpperSuccessor_m (κ D U H j a b m L T F) in M using I :=
  ⟪Append_d(U,H,T,b,F) ∧ Stages_d(D,T,L) ∧
    Leg_d(T,j,H,m) ∧
    (∀ e, Leg_d(D,a,b,e) → ∃ f, Leg_d(T,j,H,f) ∧ Left_d(D,a,b,e,f)) ∧
    (∀ f, Leg_d(T,j,H,f) → Same_d(f,m) ∨ ∃ e, Left_d(D,a,b,e,f)) ∧
    (∀ f d, Leg_d(T,j,H,f) → Right_d(D,a,b,d,f) → Same_d(f,m)) ∧
    Light_d(κ,T,H) ∧ (∀ k ∈ H, Light_d(κ,U,k) ↔ Light_d(κ,T,k)) ∧
    (NarrowLevels_d(U,H,κ) → b ∈ κ → NarrowLevels_d(T,L,κ))⟫

set_predicate UpperSuccessorLaw_d / morassTwoUpperSuccessorLaw_m () in M using I :=
  ⟪∀ ω κ D N U H j a A b i m L,
    Formula.satisfies_isOmega_iff(ω) → ω ∈ κ → Formula.satisfies_isRegularCardinal_iff(κ) →
    Formula.satisfies_isOrdinal_iff(N) → Diagram_d(D,N) → b ∈ N → Light_d(κ,D,b) →
    Formula.satisfies_isOrdinal_iff(H) → Formula.satisfies_isSuccessor_iff(H,j) →
    Stages_d(D,U,H) → Cell_d(U,j,a,A) → Light_d(κ,U,j) →
    Embedding_d(D,a,b,m) → Right_d(D,a,b,i,m) → Formula.satisfies_isSuccessor_iff(L,H) →
    ∃ T F, UpperSuccessor_d(κ,D,U,H,j,a,b,m,L,T,F)⟫

end

theoremₛ UpperSuccessor_d.lights (s : UpperSuccessor_d (pairs Z) κ D U H j a b m L T F)
    (next : M.SuccessorOf L H) (old : ∀ k, M.mem k H → Light_d (pairs Z) κ U k) :
    ∀ k, M.mem k L → Light_d (pairs Z) κ T k := by
  obtain ⟨_,_,_,_,_,_,last,keep,_⟩ := s
  intro k kl
  rcases pred_cases Z next kl with rfl|kh
  · exact last
  exact (keep _ kh).mp (old _ kh)

/-- Only two individual lightness assumptions are used. They concern
the new target in the lower diagram and the old last upper row. -/
theoremₛ Stages_d.upper_successor (s : Stages_d D U H) (base : Base Z ω κ)
    (st : Stage Z D N) (bn : M.mem b N) (lower : Light_d (pairs Z) κ D b)
    (oh : M.IsOrdinal H) (hs : M.SuccessorOf H j) (last : Cell_d U j a A)
    (old : Light_d (pairs Z) κ U j) (em : Embedding_d D a b m) (rt : Right_d D a b i m)
    (next : M.SuccessorOf L H) :
    ∃ T F, UpperSuccessor_d (pairs Z) κ D U H j a b m L T F := by
  obtain ⟨W,K,bound⟩ := space Z D N
  obtain ⟨R,fam,small⟩ := bound.branch_family st base bn lower (rt.grows em) em
  obtain ⟨C,sel⟩ := ZFC.selector_l base.choice (pairs Z) K
  have ctx : UpperStep Z D N U H j a b m R W K C :=
    ⟨st,oh,hs,s,⟨A,last⟩,bn,⟨i,rt⟩,fam,bound,sel⟩
  obtain ⟨F,read⟩ := ctx.registry
  obtain ⟨T,add⟩ := append_row Z U H b F
  have leg := ctx.last_leg read add
  refine ⟨T,F,add,ctx.stages read add next,(leg m).mpr fam.right,?_,
    fun f h => fam.classify f ((leg f).mp h),?_,ctx.light base small old read add,?_,
    UpperAppend.narrow Z add next⟩
  · intro e l
    obtain ⟨f,u,v⟩ := fam.left _ l
    exact ⟨f,(leg _).mpr u,v⟩
  · intro f d h right
    have fr := (leg f).mp h
    rcases fam.classify f fr with eq|⟨e,l⟩
    · exact eq
    exact (right.not_left (fam.map f fr) Z l).elim
  intro k kh
  exact ⟨fun t _ _ c => t _ _ ((add.1 _ kh _ _).mp c),
    fun t _ _ c => t _ _ ((add.1 _ kh _ _).mpr c)⟩

def upperSuccessor : Sentence :=
  ⟨morassTwoUpperSuccessorLaw_m,morassTwoUpperSuccessorLaw_m_freeClosed⟩

theoremₛ upperSuccessor_models (h : M.Models ZFC) : M.SatisfiesSentence upperSuccessor := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoUpperSuccessorLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D N U H j a A b i m L hw wk reg ordN diag bn lower oh hs s last old em rt next
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  exact s.upper_successor base ⟨ordN,diag⟩ bn lower oh hs last old em rt next

theoremₛ upperSuccessor_derives : Derives ZFC upperSuccessor :=
  of_models (.zf .extensionality) fun _ => upperSuccessor_models

theoremₛ upperSuccessor_in_L_derives : Derives ZF (inL upperSuccessor) :=
  in_L _ fun _ h => upperSuccessor_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
