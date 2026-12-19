import MorassAgreement
import YesMetaZFC.SetTheory.Card.SmallUnion

/-! # Small definable covers in a model

A size bound includes an actual injection into an ordinal below the
regular base. Families used in a union are collected by the internal
fibre operation, including when a fibre happens to be empty.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Few_d / few_m (κ A) in M using I :=
  ⟪∃ a ∈ κ, Formula.satisfies_cardinalLessOrEqual_iff(A,a)⟫

structure Base (Z : M.Models ZF) (ω κ : M.Domain) : Prop where
  choice : M.Models ZFC
  hw : M.IsOmega ω
  wk : M.mem ω κ
  reg : M.IsRegularCardinal (pairs Z) κ

theoremₛ Base.ord (b : Base Z ω κ) : M.IsOrdinal κ := b.reg.isCardinal.1

theoremₛ Base.lim (b : Base Z ω κ) : M.IsLimitOrdinal κ := by
  obtain ⟨_,s⟩ := b.reg.hasCofinalSequence
  exact s.isLimitOrdinal

theoremₛ smaller (Z : M.Models ZF) (a : M.CardinalLessOrEqual (pairs Z) A B)
    (b : M.CardinalLessOrEqual (pairs Z) B C) : M.CardinalLessOrEqual (pairs Z) A C := by
  obtain ⟨_,p⟩ := a
  obtain ⟨_,q⟩ := b
  exact ZF.exists_compositionInjection Z (pairs Z) p q

theoremₛ Few_d.subsize (a : Few_d (pairs Z) κ A)
    (b : M.CardinalLessOrEqual (pairs Z) B A) : Few_d (pairs Z) κ B := by
  obtain ⟨_,h,i⟩ := a
  exact ⟨_,h,smaller Z b i⟩

theoremₛ Few_d.sub (a : Few_d (pairs Z) κ A)
    (b : M.MemberSubset B A) : Few_d (pairs Z) κ B :=
  a.subsize (ZF.exists_inclusionInjection Z (pairs Z) b)

theoremₛ few_mem (Z : M.Models ZF) (a : M.mem i κ) : Few_d (pairs Z) κ i :=
  ⟨_,a,ZF.exists_inclusionInjection Z (pairs Z) (sub_id _)⟩

theoremₛ Few_d.strict (a : Few_d (pairs Z) κ A) (kc : M.IsCardinal (pairs Z) κ) :
    ¬ M.CardinalLessOrEqual (pairs Z) κ A := by
  intro h
  obtain ⟨i,ik,c⟩ := a
  exact kc.2 i ik (ZF.equinumerous_of_cardinalLessOrEqual Z (pairs Z)
    (ZF.exists_inclusionInjection Z (pairs Z) (kc.1.transitive _ ik)) (smaller Z h c))

theoremₛ Few_d.below (a : Few_d (pairs Z) κ i) (kc : M.IsCardinal (pairs Z) κ)
    (o : M.IsOrdinal i) : M.mem i κ := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) o kc.1 with e|m|m
  · subst i
    exact (a.strict kc (ZF.exists_inclusionInjection Z (pairs Z) (sub_id _))).elim
  · exact m
  exact (a.strict kc (ZF.exists_inclusionInjection Z (pairs Z) (o.transitive _ m))).elim

theoremₛ Base.finite (b : Base Z ω κ) (a : Finite_d (pairs Z) ω A) : Few_d (pairs Z) κ A :=
  ⟨_,b.wk,ZF.finite_countable_l (pairs Z) Z b.hw a⟩

theoremₛ Base.one (b : Base Z ω κ) (h : ∀ x y, M.mem x A → M.mem y A → x = y) :
    Few_d (pairs Z) κ A := b.finite ((tiny_one Z b.hw h).finite (fun _ a => a))

theoremₛ Base.union (b : Base Z ω κ) (f : Few_d (pairs Z) κ A)
    (g : Few_d (pairs Z) κ B) (u : M.IsUnionOfTwo U A B) : Few_d (pairs Z) κ U := by
  obtain ⟨_,ak,x⟩ := f
  obtain ⟨_,lk,y⟩ := g
  obtain ⟨_,nk,n,an,ln⟩ := ZF.common_cardinal_l (pairs Z) Z b.ord b.wk ak lk
  exact ⟨_,nk,ZF.infinite_union_two_l (pairs Z) Z b.hw n (smaller Z x an) (smaller Z y ln) u⟩

theoremₛ Base.cover (b : Base Z ω κ) {n : Nat} (φ : BinarySchema n) (ρ : Env M n)
    (sj : Few_d (pairs Z) κ J)
    (each : ∀ i, M.mem i J → ∀ D, (∀ x, M.mem x D ↔ M.mem x A ∧ φ.denote ρ i x) →
      Few_d (pairs Z) κ D)
    (all : ∀ x, M.mem x A → ∃ i, M.mem i J ∧ φ.denote ρ i x) :
    Few_d (pairs Z) κ A := by
  let I := pairs Z
  obtain ⟨_,_,F,g,data⟩ := ZF.fiber_function_l I Z φ ρ J A
  obtainₛ D, d := ⟪ranₛ(F)⟫ using I
  have gf : M.IsSetFunctionFromTo I F J D :=
    ⟨g.1,g.2.1,fun i ij => (g.2.2 i ij).imp fun _ v => ⟨(d _).mpr ⟨i,v.2⟩,v.2⟩⟩
  have onto : M.IsSetSurjectiveOnto I F J D :=
    fun _ h => ((d _).mp h).imp fun _ e => ⟨g.input_mem_of_pairMember e,e⟩
  obtain ⟨_,mk,c⟩ := sj.subsize (ZFC.surjection_bound_l I b.choice gf onto)
  refine ZFC.small_union_l I b.choice b.hw b.reg b.wk mk c ?_ ?_
  · intro x
    constructor
    · intro xa
      obtain ⟨i,ij,r⟩ := all x xa
      obtain ⟨V,vd,e⟩ := gf.2.2 _ ij
      exact ⟨V,vd,(((data i V).mp e).2 x).mpr ⟨xa,r⟩⟩
    · rintro ⟨V,vd,m⟩
      obtain ⟨i,iv⟩ := (d _).mp vd
      exact ((((data i V).mp iv).2 x).mp m).1
  intro V vd
  obtain ⟨i,iv⟩ := (d _).mp vd
  exact each _ (g.input_mem_of_pairMember iv) V ((data _ _).mp iv).2

end InfinitaryCombinatorics.Jensen.Morass
