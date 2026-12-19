import MorassDiagram

/-! # Internal sizes and the universal gap-one sentence

All ordinals, map families, cardinal comparisons and regularity tests
are taken in the same model. In particular the top is its own Hartogs
number of the base, even after relativizing the sentence to L.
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

set_predicate Fibre_d / fibre_m (A i F) in M :=
  ⟪∀ f, f ∈ F ↔ rd_entry0_sat_l(i,f,A)⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Narrow_d / narrow_m (κ j w A) in M using I :=
  ⟪w ∈ κ ∧ ∀ i ∈ j, ∃ F, Fibre_d(A,i,F) ∧ ¬ Formula.satisfies_cardinalLessOrEqual_iff(κ,F)⟫

set_predicate Simplified_d / simplified_m (κ θ D) in M using I :=
  ⟪(∃ h, Formula.satisfies_isSuccessor_iff(h,κ) ∧ Diagram_d(D,h)) ∧
    (∀ j ∈ κ, ∀ w A, Cell_d(D,j,w,A) → Narrow_d(κ,j,w,A)) ∧
    ∃ A, Cell_d(D,κ,θ,A)⟫

set_predicate Exists_d / existsMorass_m (κ θ) in M using I :=
  ⟪∃ D, Simplified_d(κ,θ,D)⟫

set_predicate Law_d / law_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) →
    (Formula.satisfies_isCardinal_iff(κ) ∧ ω ∈ κ) → Formula.satisfies_isRegularCardinal_iff(κ) →
    hartogs_sat_l(θ,κ) → Exists_d(κ,θ)⟫

end

def statement : Sentence := ⟨law_m,law_m_freeClosed⟩

theoremₛ statement_iff (Z : M.Models ZF) :
    M.SatisfiesSentence statement ↔ ∀ ω κ θ, M.IsOmega ω →
      M.IsUncountableCardinal (pairs Z) ω κ → M.IsRegularCardinal (pairs Z) κ →
      M.IsHartogsNumber (pairs Z) θ κ → Exists_d (pairs Z) κ θ := by
  rw [Structure.satisfiesSentence_iff]
  have step f := law_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

theoremₛ Table_d.cell (d : Table_d D h) (jh : M.mem j h) :
    ∃ w A, Cell_d D j w A := d.1 _ jh

theoremₛ Table_d.eq (d : Table_d D h) (jh : M.mem j h)
    (a : Cell_d D j w A) (b : Cell_d D j v B) :
    w = v ∧ A = B := d.2 j jh w A v B a b

theoremₛ Diagram_d.row (d : Diagram_d D h) (jh : M.mem j h) (a : Cell_d D j w A) :
    Row_d D j w A := d.2 j jh w A a

theoremₛ Arrow_d.fn (a : Arrow_d u w f) : Fn0_d u w f := a.1

theoremₛ Arrow_d.strict (a : Arrow_d u w f) (b : Rd_entry_d x v f)
    (c : Rd_entry_d y z f) : M.mem x y ↔ M.mem v z := a.2 _ _ _ _ b c

theoremₛ Row_d.map (a : Row_d D j w A) (ij : M.mem i j) (b : Cell_d D i u B)
    (m : Rd_entry_d i f A) : Arrow_d u w f := a.2.2.2.1 _ ij _ _ b _ m

theoremₛ Row_d.triangle (a : Row_d D j w A) (ik : M.mem i k) (kj : M.mem k j)
    (b : Cell_d D k v B) : Triangle_d i k B A := a.2.2.2.2.1 _ kj _ _ b _ ik

theoremₛ Row_d.fork (a : Row_d D j w A) (s : M.SuccessorOf j i) (b : Cell_d D i u B) :
    Fork_d i u A := a.2.2.2.2.2.1 _ s.predecessor_mem _ _ b s

theoremₛ Row_d.directed (a : Row_d D j w A) (l : M.IsLimitOrdinal j) (ij : M.mem i j)
    (m : Rd_entry_d i f A) (n : Rd_entry_d i g A) :
    Join_d D i j A f g := a.2.2.2.2.2.2.1 l _ ij _ _ m n

theoremₛ Row_d.cover (a : Row_d D j w A) (ij : M.mem i j) (yw : M.mem y w) :
    ∃ k, M.mem k j ∧ ∃ f x, Rd_entry_d k f A ∧ Rd_entry_d x y f :=
  a.2.2.2.2.2.2.2 _ ij _ yw

end InfinitaryCombinatorics.Jensen.Morass
