import Formalizations.CHBracket.Codec

/-!
# Closedness of the colour-embedding witness relation

Forward equalities pass to the limit bit by bit. In the reverse
direction the chosen inverse bounds supply a fixed finite witness.
The colour reading is used only after separation is established.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Codec
variable {I C : Type} [LinearOrder I] {π : ℕ → I} {J : Z → Z}

variable {f : A Λ → Z → Z → C} {g : A Λ} {u : Code C}

def Relation (π : ℕ → I) (f : A Λ → Z → Z → C) (g : A Λ) := Valid π (f g)

omit [LinearOrder Λ] in
theorem approx_valid (h : Witness.Approx (Relation π f) g u) (m : ℕ) :
    ∃ y v, Valid π (f y) v ∧ Witness.EqTo m u v := by
  obtain ⟨y,_,v,w,e⟩ := h m _ univ_mem
  exact ⟨y,v,w,e⟩

omit [LinearOrder Λ] in
theorem limits (h : Witness.Approx (Relation π f) g u) :
    (∀ n, FirstBound (val u) n (u n).2.1) ∧
      (∀ n, TailBound π (val u) n (u n).2.2.1) := by
  constructor
  · intro n a b l
    let m := max (n+1) (u n).2.1
    obtain ⟨y,v,w,e⟩ := approx_valid h m
    have bound := w.2.1 n a b l
    rw [← e n (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))] at bound
    obtain ⟨i,k,diff⟩ := bound
    have small : i < m := k.trans_le (le_max_right _ _)
    exact ⟨i,k,fun eq => diff (((close e a).1 _ small).symm.trans
      (eq.trans ((close e b).1 _ small)))⟩
  intro n a b eq l
  let m := max (n+1) (u n).2.2.1
  obtain ⟨y,v,w,e⟩ := approx_valid h m
  have bound := w.2.2.1 n a b eq l
  rw [← e n (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))] at bound
  obtain ⟨i,k,le,diff⟩ := bound
  have small : i < m := k.trans_le (le_max_right _ _)
  exact ⟨i,k,le,fun d => diff (((close e a).2 _ small).symm.trans
    (d.trans ((close e b).2 _ small)))⟩

omit [LinearOrder Λ] in
theorem embedding (h : Witness.Approx (Relation π f) g u) : Iterated π (val u) := by
  obtain ⟨first,tail⟩ := limits h
  refine ⟨cont u,fun a b => ⟨fun e => funext fun n => ?_,fun e => funext fun n => ?_⟩,
    fun a b l i => ⟨fun e n k => ?_,fun e n k => ?_⟩⟩
  · by_contra ne
    obtain ⟨j,_,d⟩ := first n a b ne
    exact d (congrFun e j)
  · obtain ⟨_,v,t,d⟩ := approx_valid h (n+1)
    exact ((close d a).1 n (Nat.lt_succ_self n)).trans
      ((congrFun ((t.1.first _ _).mpr e) n).trans ((close d b).1 n (Nat.lt_succ_self n)).symm)
  · by_contra ne
    obtain ⟨j,_,le,d⟩ := tail n a b l ne
    exact d (e j (le.trans k))
  obtain ⟨_,v,t,d⟩ := approx_valid h (n+1)
  exact ((close d a).2 n (Nat.lt_succ_self n)).trans
    (((t.1.atCut _ _ l _).mpr e n k).trans ((close d b).2 n (Nat.lt_succ_self n)).symm)

omit [LinearOrder Λ] in
theorem stable (π : ℕ → I) (read : Joint f) : Witness.Stable (Relation π f) := by
  intro g u h
  have it := embedding h
  refine ⟨it,(limits h).1,(limits h).2,fun a b k => ?_⟩
  have ne : (val u a).1 ≠ (val u b).1 := by
    obtain ⟨n,_,d,_⟩ := k
    exact fun eq => d (congrFun ((it.first _ _).mp eq) n)
  obtain ⟨N,hN,L,hL,H⟩ := mem_nhds_prod_iff.mp
    (show {z : A Λ × Z × Z | f z.1 z.2.1 z.2.2 = f g (val u a) (val u b)} ∈
      𝓝 (g,val u a,val u b) from read _ _ _ ne)
  obtain ⟨A,hA,B,hB,l⟩ := mem_nhds_prod_iff.mp hL
  obtain ⟨n,na⟩ := Close.inside hA
  obtain ⟨m,mb⟩ := Close.inside hB
  obtain ⟨y,hy,v,t,e⟩ := h (max n m + 1) N hN
  have eq : f y (val v a) (val v b) = f g (val u a) (val u b) :=
    H (a := (y,val v a,val v b)) ⟨hy,l ⟨na _ ((close e a).shorten (by omega)),
      mb _ ((close e b).shorten (by omega))⟩⟩
  have same : palette u = palette v := congrArg (fun r : Row C 0 => r.2.2.2) (e _ (by omega))
  rw [← eq,same]
  exact t.2.2.2 a b k

end Codec

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
