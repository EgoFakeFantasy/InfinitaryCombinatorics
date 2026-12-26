import MorassStatement

/-! # Jensen's diamond on a stationary set

A sequence has domain κ. Its values are literal subsets of the
corresponding indices. Each target subset of κ is guessed on S in
every club. All quantifiers, including those over clubs and sets of
ordinals, are interpreted in the same model.

The failure test is bounded, so a collapse of a transitive level can
read it without an internal power set.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Diamond
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate Agrees_d / agreesDiamond_m (x i y) in M :=
  ⟪∀ b ∈ i, b ∈ y ↔ b ∈ x⟫

set_predicate Hit_d / hitDiamond_m (S D x C) in M :=
  ⟪∃ i ∈ C, i ∈ S ∧ ∃ p ∈ D, ∃ z ∈ p, ∃ y ∈ z,
    kpair0_sat_l(p,i,y) ∧ Agrees_d(x,i,y)⟫

set_predicate Bad_d / badDiamond_m (κ S D p) in M :=
  ⟪∃ z ∈ p, ∃ x ∈ z, ∃ C ∈ z, kpair0_sat_l(p,x,C) ∧
    x ⊆ κ ∧ Oc_club_d(κ,C) ∧ ¬ Hit_d(S,D,x,C)⟫

theoremₛ hit_delta {m} (S D x C : Term m) : (hitDiamond_m S D x C).IsDelta0 :=
  .existsMem _ (.conj (.mem ..) (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.forallMem _ (.iff (.mem ..) (.mem ..))))))))

theoremₛ bad_delta {m} (κ S D p : Term m) : (badDiamond_m κ S D p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.conj (.atom ..) (.conj (oc_club_delta_l ..) (.neg (hit_delta ..)))))))

theoremₛ both (k : KPair_d M p x y) : ∃ z, M.mem z p ∧ M.mem x z ∧ M.mem y z := by
  obtain ⟨_,z,_,a,b⟩ := k
  exact ⟨z,(b _).mpr (.inr rfl),(a _).mpr (.inl rfl),(a _).mpr (.inr rfl)⟩

theoremₛ hit_iff : Hit_d S D x C ↔
    ∃ i, M.mem i C ∧ M.mem i S ∧ ∃ y, Rd_entry_d i y D ∧ Agrees_d x i y := by
  constructor
  · rintro ⟨i,ic,is,p,pd,_,_,y,_,k,a⟩
    exact ⟨i,ic,is,y,⟨p,k,pd⟩,a⟩
  rintro ⟨i,ic,is,y,⟨p,k,pd⟩,a⟩
  obtain ⟨z,zp,_,yz⟩ := both k
  exact ⟨i,ic,is,p,pd,z,zp,y,yz,k,a⟩

theoremₛ bad_iff : Bad_d κ S D p ↔
    ∃ x C, KPair_d M p x C ∧ M.MemberSubset x κ ∧ Oc_club_d κ C ∧ ¬ Hit_d S D x C := by
  constructor
  · rintro ⟨_,_,x,_,C,_,b⟩
    exact ⟨x,C,b⟩
  rintro ⟨x,C,k,a⟩
  obtain ⟨z,zp,xz,cz⟩ := both k
  exact ⟨z,zp,x,xz,C,cz,k,a⟩

set_predicate Sequence_d / seqDiamond_m (κ S P D) in M :=
  ⟪fn0_sat_l(κ,P,D) ∧ (∀ i y, rd_entry0_sat_l(i,y,D) → y ⊆ i) ∧
    ∀ x C, x ⊆ κ → Oc_club_d(κ,C) → Hit_d(S,D,x,C)⟫

set_predicate Exists_d / existsDiamond_m (κ S) in M :=
  ⟪∃ P D, Formula.satisfies_isPowerSet_iff(P,κ) ∧ Sequence_d(κ,S,P,D)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Law_d / lawDiamond_m () in M using I :=
  ⟪∀ ω κ S, Formula.satisfies_isOmega_iff(ω) →
    (Formula.satisfies_isCardinal_iff(κ) ∧ ω ∈ κ) → Formula.satisfies_isRegularCardinal_iff(κ) →
    Oc_stationary_d(κ,S) → Exists_d(κ,S)⟫

def statement : Sentence := ⟨lawDiamond_m,lawDiamond_m_freeClosed⟩

theoremₛ statement_iff (Z : M.Models ZF) :
    M.SatisfiesSentence statement ↔ ∀ ω κ S, M.IsOmega ω →
      M.IsUncountableCardinal (pairs Z) ω κ → M.IsRegularCardinal (pairs Z) κ →
      Oc_stationary_d κ S → Exists_d κ S := by
  rw [Structure.satisfiesSentence_iff]
  have step f := lawDiamond_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

theoremₛ agrees_iff (sub : M.MemberSubset y i) :
    Agrees_d x i y ↔ Trace x i y := by
  constructor
  · intro h z
    exact ⟨fun m => ⟨(h z (sub _ m)).mp m,sub _ m⟩,fun m => (h z m.2).mpr m.1⟩
  intro t z m
  exact (t z).trans (and_iff_left m)

theoremₛ sequence_iff : Sequence_d κ S P D ↔
    Fn0_d κ P D ∧ (∀ i y, Rd_entry_d i y D → M.MemberSubset y i) ∧
    ∀ x C, M.MemberSubset x κ → Oc_club_d κ C →
      ∃ i, M.mem i C ∧ M.mem i S ∧ ∃ y, Rd_entry_d i y D ∧ Trace x i y := by
  constructor
  · rintro ⟨f,s,h⟩
    refine ⟨f,s,fun x C a b => ?_⟩
    obtain ⟨i,m,n,y,e,t⟩ := hit_iff.mp (h x C a b)
    exact ⟨i,m,n,y,e,(agrees_iff (s _ _ e)).mp t⟩
  rintro ⟨f,s,h⟩
  refine ⟨f,s,fun x C a b => hit_iff.mpr ?_⟩
  obtain ⟨i,m,n,y,e,t⟩ := h x C a b
  exact ⟨i,m,n,y,e,(agrees_iff (s _ _ e)).mpr t⟩

end InfinitaryCombinatorics.Jensen.Diamond
