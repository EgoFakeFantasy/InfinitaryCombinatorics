import ScheduleTasks

/-! # Batching a phase at a finite support

Use one event per support and phase. Its output collects the
answers for all tuples over that support. The first slot is
reserved for a lower level in the base stock. At the top it may
repeat the first query argument. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q h o G H J K O S γ δ η ξ  : M.Domain}
open YesMetaZFC.SetTheory.Internal

theoremₛ Inputs_d.mono (h : Inputs_d p m i x y k a b) (s : M.MemberSubset p X) :
    Inputs_d X m i x y k a b := by
  obtain ⟨v,r,t,u,l,d,e⟩ := h
  exact ⟨s _ v,s _ r,s _ t,s _ u,s _ l,s _ d,s _ e⟩

theoremₛ Inputs_d.support (h : Inputs_d X m i x y k a b) (Z : M.Models ZF)
    (hw : M.IsOmega ω) : ∃ p, Finite_d (pairs Z) ω p ∧ M.MemberSubset p X ∧
      Inputs_d p m i x y k a b := by
  obtain ⟨v,r,t,u,l,d,e⟩ := h
  obtainₛ p, cut := ⟪z ∈ X | Same_d(z,m) ∨ (Same_d(z,i) ∨ Same_d(z,x) ∨ Same_d(z,y)) ∨
    (Same_d(z,k) ∨ Same_d(z,a) ∨ Same_d(z,b))⟫
  have f := (tiny_single Z hw m).union hw
    ((tiny_three Z hw i x y).union hw (tiny_three Z hw k a b))
  refine ⟨p,f.finite fun z hz => ((cut z).mp hz).2,fun z hz => ((cut z).mp hz).1,?_⟩
  exact ⟨(cut m).mpr ⟨v,.inl rfl⟩,(cut i).mpr ⟨r,.inr (.inl (.inl rfl))⟩,
    (cut x).mpr ⟨t,.inr (.inl (.inr (.inl rfl)))⟩,
    (cut y).mpr ⟨u,.inr (.inl (.inr (.inr rfl)))⟩,
    (cut k).mpr ⟨l,.inr (.inr (.inl rfl))⟩,
    (cut a).mpr ⟨d,.inr (.inr (.inr (.inl rfl)))⟩,
    (cut b).mpr ⟨e,.inr (.inr (.inr (.inr rfl)))⟩⟩

theoremₛ tiny_args (Z : M.Models ZF) (hw : M.IsOmega ω) {d : Nat}
    (φ : BinarySchema d) (ρ : Env M d) (U p : M.Domain)
    (R : M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop)
    (read : ∀ w z, φ.denote ρ w z ↔ ∃ m i x y k a b, Args_d w m i x y k a b ∧
      R m i x y k a b z)
    (fp : Finite_d (pairs Z) ω p) (each : ∀ m i x y k a b, Tiny Z ω (R m i x y k a b)) :
    Tiny Z ω (fun z => M.mem z U ∧ ∃ m i x y k a b, Inputs_d p m i x y k a b ∧
      R m i x y k a b z) := by
  classical
  obtain ⟨A,fa,r⟩ := args_bound Z hw fp
  have u : ∀ w, M.mem w A → Tiny Z ω (φ.denote ρ w) := by
    intro w _
    by_cases g : ∃ m i x y k a b, Args_d w m i x y k a b
    · obtain ⟨m,i,x,y,k,a,b,h⟩ := g
      apply (each m i x y k a b).sub
      intro z e
      obtain ⟨_,_,_,_,_,_,_,t,c⟩ := (read w z).mp e
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h.inj t
      exact c
    apply (tiny_single Z hw ω).sub
    intro z e
    obtain ⟨_,_,_,_,_,_,_,t,_⟩ := (read w z).mp e
    exact (g ⟨_,_,_,_,_,_,_,t⟩).elim
  apply (tiny_fiber Z hw φ ρ A U _ (fun _ _ => Iff.rfl) fa u).sub
  rintro z ⟨zu,m,i,x,y,k,a,b,t,c⟩
  obtain ⟨w,e⟩ := args_ex Z m i x y k a b
  exact ⟨zu,w,r _ _ _ _ _ _ _ _ e t,(read w z).mpr ⟨_,_,_,_,_,_,_,e,c⟩⟩

set_predicate Packet_d / packet_m (U L n w z) in M :=
  ⟪∃ m i x y k a b, Args_d(w,m,i,x,y,k,a,b) ∧ Act_d(U,L,n,i,x,y,k,a,b,z)⟫

set_predicate Ask_d / ask_m (U L n p z) in M :=
  ⟪∃ m i x y k a b, Inputs_d(p,m,i,x,y,k,a,b) ∧ Act_d(U,L,n,i,x,y,k,a,b,z)⟫

theoremₛ Ask_d.bound (h : Ask_d U L n p z) : M.mem z U := by
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := h
  exact g.bound

theoremₛ ask_tiny (Z : M.Models ZF) (hw : M.IsOmega ω) (o : Order L U)
    (n : M.Domain) (fp : Finite_d (pairs Z) ω p) : Tiny Z ω (Ask_d U L n p) := by
  let ρ : Env M 3 := (⟨fun _ => U,fun _ => U⟩ : Env M 1).push L |>.push n
  let φ : BinarySchema 3 := {
    code := closedₛ packet_m
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read w z : φ.denote ρ w z ↔ Packet_d U L n w z :=
    readₛ packet_sat_l Z.1 ..
  have f := tiny_args Z hw φ ρ U p (fun _ => Act_d U L n) read fp
    (fun _ i x y k a b => act_tiny Z hw o n i x y k a b)
  exact f.sub fun _ h => ⟨h.bound,h⟩


end InfinitaryCombinatorics.Jensen.Fine
