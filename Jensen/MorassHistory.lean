import MorassGather

/-! # Coherence of the history and its diagonal

At a limit all three levels of every earlier state occur below
the limit. Agreement on the diagonal gives agreement on each of
these complete initial segments.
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

set_predicate Continues_d / continuesMorass_m (R h D S) in M :=
  ⟪∀ i ∈ h, ∀ E T n, Cell_d(R,i,E,T) → Depth_d(i,n) → Unchanged_d(E,T,D,S,n)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate BuildStep_d / buildStepMorass_m (κ G B R z) in M using I :=
  ⟪∃ h D S n, Formula.satisfies_isDomain_iff(h,R) ∧ kpair_sat_l(z,D,S) ∧
    Depth_d(h,n) ∧ Built_d(κ,G,B,D,S,n) ∧ Continues_d(R,h,D,S)⟫

structure History (Z : M.Models ZF) (κ G B R h : M.Domain) : Prop where
  seq : M.IsSequenceOfLength (pairs Z) R h
  states : ∀ i, M.mem i h → ∃ D S n, Cell_d R i D S ∧ Depth_d i n ∧ Built_d κ G B D S n
  link : ∀ i j, M.mem i j → M.mem j h → ∀ D S E T n,
    Cell_d R i D S → Cell_d R j E T → Depth_d i n → Unchanged_d D S E T n

theoremₛ read_history (Z : M.Models ZF) {l : Nat} {φ : BinarySchema l} {ρ : Env M l}
    (read : ∀ R z, φ.denote ρ R z ↔ BuildStep_d (pairs Z) κ G B R z)
    (run : M.IsRecursiveSequence (pairs Z) (φ.denote ρ) R h) : History Z κ G B R h := by
  have step {i z} (ih : M.mem i h) (iz : Rd_entry_d i z R) :
      ∃ D S n, KPair_d M z D S ∧ Depth_d i n ∧ Built_d κ G B D S n ∧ Continues_d R i D S := by
    obtain ⟨F,r,u⟩ := run.2 i ih z iz
    obtain ⟨j,D,S,n,dom,p,d,b,t⟩ := (read _ _).mp u
    have dom' := r.isDomainOf run.1.2.2 (run.1.1.transitive _ ih)
    obtain rfl := dom.eq Z.1 dom'
    exact ⟨D,S,n,p,d,b,fun _ m _ _ _ c => t _ m _ _ _ ((restrict_cells r m).mpr c)⟩
  refine ⟨run.1,?_,?_⟩
  · intro i ih
    obtain ⟨z,e⟩ := (run.1.2.2 _).mp ih
    obtain ⟨D,S,n,p,d,b,_⟩ := step ih e
    exact ⟨D,S,n,⟨z,e,p⟩,d,b⟩
  rintro i j ij jh D S E T n c ⟨z,jz,p⟩ d
  obtain ⟨_,_,_,p',_,_,t⟩ := step jh jz
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M p p'
  exact t _ ij _ _ _ c d

theoremₛ History.continues (hist : History Z κ G B R h) (lim : M.IsLimitOrdinal h)
    (a : Diagonal_d R D S h) : Continues_d R h D S := by
  intro i ih E T n ci d
  have nh := d.below Z lim ih
  have same (j) (jn : M.mem j n) :
      (∀ w A, Cell_d D j w A ↔ Cell_d E j w A) ∧
      ∀ x k b, Located_d S j x k b ↔ Located_d T j x k b := by
    have jh := lim.1.transitive _ nh _ jn
    rcases lim.1.compare_eq_l Z.1 jh ih with rfl|ji|ij
    · exact a _ jh _ _ ci
    · obtain ⟨F,U,m,cj,e,b⟩ := hist.states _ jh
      have c := hist.link _ _ ji ih _ _ _ _ _ cj ci e
      have jm := e.above b.1
      have u := a _ jh _ _ cj
      exact ⟨fun _ _ => (u.1 _ _).trans (c.1 _ jm _ _).symm,
        fun _ _ _ => (u.2 _ _ _).trans (c.2 _ jm _ _ _).symm⟩
    obtain ⟨F,U,_,cj,_⟩ := hist.states _ jh
    have c := hist.link _ _ ij jh _ _ _ _ _ ci cj d
    have u := a _ jh _ _ cj
    exact ⟨fun _ _ => (u.1 _ _).trans (c.1 _ jn _ _),
      fun _ _ _ => (u.2 _ _ _).trans (c.2 _ jn _ _ _)⟩
  exact ⟨fun _ m => (same _ m).1,fun _ m => (same _ m).2⟩

end InfinitaryCombinatorics.Jensen.Morass
