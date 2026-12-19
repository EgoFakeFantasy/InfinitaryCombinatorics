import BaseOrigin

/-! # Base instructions

The marker of a lower level activates every phase at that level
and evaluation of names over it. In the other direction, a set
reveals its origin and all three coordinates of its first name.
The latter instruction is single-valued in the four coordinates
by uniqueness of the origin. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q o G H J K O S γ δ η ξ i' x' y' k' a' b' c' d' p' q' r' s' t' z' w' m' v' G' : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable {Z : M.Models ZF} {D₀ : Nat}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Replay_d / replay_m (ω U n m i x y k a b z) in M using I :=
  ⟪∃ N, Under_d(ω,U,m,N) ∧ Inputs_d(m,i,i,x,y,k,a,b) ∧ Act_d(m,N,n,i,x,y,k,a,b,z)⟫

set_predicate Evaluate_d / evaluate_m (ω U m i x y z) in M using I :=
  ⟪∃ N, Under_d(ω,U,m,N) ∧ Name_d(m,z,i,x,y)⟫

set_predicate Decode_d / decode_m (ω U m z) in M using I :=
  ⟪∃ V N r s t, Born_d(ω,U,m,V,N,r,s,t) ∧
    (Same_d(z,V) ∨ Same_d(z,r) ∨ Same_d(z,s) ∨ Same_d(z,t))⟫

set_predicate Feed_d / feed_m (ω U n m i x y k a b z) in M using I :=
  ⟪Replay_d(ω,U,n,m,i,x,y,k,a,b,z) ∨ Evaluate_d(ω,U,m,i,x,y,z) ∨ Decode_d(ω,U,m,z)⟫

set_predicate FeedPacket_d / feedPacket_m (ω U n w z) in M using I :=
  ⟪∃ m i x y k a b, Args_d(w,m,i,x,y,k,a,b) ∧ Feed_d(ω,U,n,m,i,x,y,k,a,b,z)⟫

set_predicate Supply_d / supply_m (ω U n p z) in M using I :=
  ⟪Same_d(z,n) ∨ ∃ m i x y k a b, Inputs_d(p,m,i,x,y,k,a,b) ∧
    Feed_d(ω,U,n,m,i,x,y,k,a,b,z)⟫

end

theoremₛ Feed_d.mono (h : Feed_d (pairs Z) ω U n m i x y k a b z) (s : M.MemberSubset U T) :
    Feed_d (pairs Z) ω T n m i x y k a b z := by
  rcases h with ⟨_,v,g⟩|⟨_,v,g⟩|⟨_,_,_,_,_,⟨v,g⟩,t⟩
  · exact .inl ⟨_,v.mono s,g⟩
  · exact .inr (.inl ⟨_,v.mono s,g⟩)
  exact .inr (.inr ⟨_,_,_,_,_,⟨v.mono s,g⟩,t⟩)

theoremₛ Feed_d.localize (h : Feed_d (pairs Z) ω U n m i x y k a b z)
    (hw : M.IsOmega ω) (v : Layer_d (pairs Z) ω δ V N) (mv : M.mem m V) :
    Feed_d (pairs Z) ω V n m i x y k a b z := by
  rcases h with ⟨_,u,g⟩|⟨_,u,g⟩|⟨_,_,_,_,_,⟨u,nm,g⟩,t⟩
  · exact .inl ⟨_,⟨mv,u.2⟩,g⟩
  · exact .inr (.inl ⟨_,⟨mv,u.2⟩,g⟩)
  exact .inr (.inr ⟨_,_,_,_,_,⟨u.before v hw mv nm,nm,g⟩,t⟩)

theoremₛ Feed_d.bound (h : Feed_d (pairs Z) ω U n m i x y k a b z)
    (hw : M.IsOmega ω) (l : Layer_d (pairs Z) ω γ U L) : M.mem z U := by
  have tr := l.tr hw
  rcases h with ⟨_,v,_,g⟩|⟨_,v,g⟩|⟨V,N,r,s,t,⟨v,_,g⟩,d⟩
  · exact tr _ v.1 _ g.bound
  · exact v.draw hw l g
  have a := tr V v.1
  rcases d with rfl|rfl|rfl|rfl
  · exact v.1
  · exact a _ g.1.1
  · exact a _ g.1.2.1
  exact a _ g.1.2.2.1

theoremₛ Supply_d.bound (h : Supply_d (pairs Z) ω U n p z)
    (hw : M.IsOmega ω) (l : Layer_d (pairs Z) ω γ U L) (nw : M.mem n ω) : M.mem z U := by
  rcases h with rfl|⟨_,_,_,_,_,_,_,_,u⟩
  · exact (l.stage hw).2.2.1 _ nw
  exact u.bound hw l

theoremₛ replay_tiny (Z : M.Models ZF) (hw : M.IsOmega ω) (U n m i x y k a b : M.Domain) :
    Tiny Z ω (Replay_d (pairs Z) ω U n m i x y k a b) := by
  classical
  by_cases h : ∃ N, Under_d (pairs Z) ω U m N
  · obtain ⟨N,v⟩ := h
    apply (act_tiny Z hw (v.well hw) n i x y k a b).sub
    rintro z ⟨_,u,_,g⟩
    obtain rfl := v.unique u hw
    exact g
  exact (tiny_single Z hw m).sub fun _ ⟨_,u,_⟩ => (h ⟨_,u⟩).elim

theoremₛ decode_tiny (Z : M.Models ZF) (hw : M.IsOmega ω) (U m : M.Domain) :
    Tiny Z ω (Decode_d (pairs Z) ω U m) := by
  classical
  by_cases h : ∃ V N r s t, Born_d (pairs Z) ω U m V N r s t
  · obtain ⟨V,N,r,s,t,u⟩ := h
    apply ((tiny_single Z hw V).union hw (tiny_three Z hw r s t)).sub
    rintro z ⟨_,_,_,_,_,g,b⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := u.unique g hw
    exact b
  exact (tiny_single Z hw m).sub fun _ ⟨_,_,_,_,_,u,_⟩ => (h ⟨_,_,_,_,_,u⟩).elim

theoremₛ feed_tiny (Z : M.Models ZF) (hw : M.IsOmega ω) (U n m i x y k a b : M.Domain) :
    Tiny Z ω (Feed_d (pairs Z) ω U n m i x y k a b) := by
  refine (replay_tiny Z hw U n m i x y k a b).union hw (Tiny.union ?_ hw (decode_tiny Z hw U m))
  apply tiny_one Z hw
  rintro _ _ ⟨_,_,u⟩ ⟨_,_,v⟩
  exact u.2.2.2.unique Z v.2.2.2

theoremₛ supply_tiny (l : Layer_d (pairs Z) ω γ U L) (hw : M.IsOmega ω)
    (n : M.Domain) (fp : Finite_d (pairs Z) ω p) :
    Tiny Z ω (Supply_d (pairs Z) ω U n p) := by
  let ρ : Env M 3 := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push U |>.push n
  let φ : BinarySchema 3 := {
    code := closedₛ feedPacket_m
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read w z : φ.denote ρ w z ↔ FeedPacket_d (pairs Z) ω U n w z :=
    readₛ feedPacket_sat_l (pairs Z) Z.1 ..
  have tiny := tiny_args Z hw φ ρ U p (Feed_d (pairs Z) ω U n) read fp (feed_tiny Z hw U n)
  refine (tiny_single Z hw n).union hw (tiny.sub ?_)
  rintro z ⟨_,_,_,_,_,_,_,u,g⟩
  exact ⟨g.bound hw l,_,_,_,_,_,_,_,u,g⟩


end InfinitaryCombinatorics.Jensen.Fine
