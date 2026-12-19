import MorassStatement

/-! # Rigidity of a single splitting step

The two graphs at a successor give the same preimage and the same
entire prefix whenever their values coincide. We use the value at the
cut and strictness, without assuming that the jump is onto a tail.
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

set_predicate Together_d / together_m (f g x y) in M :=
  ⟪Same_d(x,y) ∧ ∀ t ∈ x, ∀ a, rd_entry0_sat_l(t,a,f) → rd_entry0_sat_l(t,a,g)⟫

set_predicate Agree_d / agree_m (i A) in M :=
  ⟪∀ f g x y z, rd_entry0_sat_l(i,f,A) → rd_entry0_sat_l(i,g,A) →
    rd_entry0_sat_l(x,z,f) → rd_entry0_sat_l(y,z,g) → Together_d(f,g,x,y)⟫

theoremₛ pred_cases (Z : M.Models ZF) (s : M.SuccessorOf j k) (ij : M.mem i j) :
    i = k ∨ M.mem i k := ((s i).mp ij).elim Or.inr fun a =>
  .inl (Z.1.eq_of_same_members _ _ a)

theoremₛ limit_or_next (Z : M.Models ZF) (jo : M.IsOrdinal j) (ij : M.mem i j) :
    M.IsLimitOrdinal j ∨ ∃ k, M.SuccessorOf j k := by
  classical
  by_cases e : ∃ k, M.SuccessorOf j k
  · exact .inr e
  refine .inl ⟨jo,⟨i,ij⟩,fun a aj => ?_⟩
  apply Classical.byContradiction
  intro b
  refine e ⟨a,fun t => ⟨fun tj => ?_,?_⟩⟩
  · rcases jo.compare_eq_l Z.1 tj aj with rfl|ta|at'
    · exact .inr fun _ => Iff.rfl
    · exact .inl ta
    exact (b ⟨_,tj,at'⟩).elim
  rintro (ta|eq)
  · exact jo.transitive _ aj _ ta
  exact (Z.1.eq_of_same_members _ _ eq).symm ▸ aj

theoremₛ Arrow_d.get (r : Arrow_d u w f) (xu : M.mem x u) :
    ∃ y, Rd_entry_d x y f := by
  obtain ⟨y,_,a⟩ := r.fn.2.1 x xu
  exact ⟨y,a⟩

theoremₛ Arrow_d.eq (r : Arrow_d u w f) (a : Rd_entry_d x y f)
    (b : Rd_entry_d x z f) : y = z := Transitions.value_unique r.fn a b

theoremₛ Arrow_d.inj (r : Arrow_d u w f) (Z : M.Models ZF) (o : M.IsOrdinal u)
    (a : Rd_entry_d x z f) (b : Rd_entry_d y z f) : x = y := by
  rcases o.compare_eq_l Z.1 (r.fn.bound_l a).1 (r.fn.bound_l b).1 with e|e|e
  · exact e
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) z ((r.strict a b).mp e)).elim
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) z ((r.strict b a).mp e)).elim

theoremₛ Arrow_d.same (r : Arrow_d u w f) (Z : M.Models ZF) (o : M.IsOrdinal u)
    (a : Rd_entry_d x z f) (b : Rd_entry_d y z f) : Together_d f f x y :=
  ⟨r.inj Z o a b,fun _ _ _ m => m⟩

theoremₛ Arrow_d.below_cut (r : Arrow_d u w f) (Z : M.Models ZF)
    (o : M.IsOrdinal u) (du : M.mem d u)
    (a : Rd_entry_d d v f) (m : ¬ M.mem v u)
    (b : Rd_entry_d x z f) (zu : M.mem z u) : M.mem x d := by
  rcases o.compare_eq_l Z.1 (r.fn.bound_l b).1 du with rfl|e|e
  · exact (m ((r.eq b a) ▸ zu)).elim
  · exact e
  exact (m (o.transitive _ zu _ ((r.strict a b).mp e))).elim

theoremₛ Arrow_d.cross (r : Arrow_d u w f) (s : Arrow_d u w g)
    (od : M.IsOrdinal d) (oe : M.IsOrdinal e) (a : Fixed_d d f) (b : Fixed_d e g) (xd : M.mem x d) (ye : M.mem y e)
    (tx : Rd_entry_d x z f) (ty : Rd_entry_d y z g) : Together_d f g x y := by
  have ex := r.eq (a x xd) tx
  have ey := s.eq (b y ye) ty
  have eq := ex.trans ey.symm
  refine ⟨eq,fun t xt v tv => ?_⟩
  have t' := a t (od.transitive _ xd _ xt)
  have t'' := b t (oe.transitive _ ye _ (eq ▸ xt))
  exact (r.eq t' tv) ▸ t''

theoremₛ Fork_d.agree (p : Fork_d i u A) (Z : M.Models ZF) (o : M.IsOrdinal u)
    (maps : ∀ f, Rd_entry_d i f A → Arrow_d u w f) : Agree_d i A := by
  obtain ⟨f,s,a,fix,b,⟨d,du,bef,v,t,out⟩,cases⟩ := p
  have r := maps _ a
  have l := maps _ b
  intro g h x y z mg mh xz yz
  rcases cases _ mg with rfl|rfl <;> rcases cases _ mh with rfl|rfl
  · exact r.same Z o xz yz
  · have xu := (r.fn.bound_l xz).1
    have zu := (r.eq (fix _ xu) xz) ▸ xu
    exact r.cross l o (o.mem du) fix bef xu (l.below_cut Z o du t out yz zu) xz yz
  · have yu := (r.fn.bound_l yz).1
    have zu := (r.eq (fix _ yu) yz) ▸ yu
    exact l.cross r (o.mem du) o bef fix (l.below_cut Z o du t out xz zu) yu xz yz
  exact l.same Z o xz yz

end InfinitaryCombinatorics.Jensen.Morass
