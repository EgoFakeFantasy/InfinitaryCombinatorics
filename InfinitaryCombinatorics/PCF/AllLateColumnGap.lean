import InfinitaryCombinatorics.PCF.ColumnPairDisjoint

/-!
# Each fixed original late row jumps for every opposite tail law on one stationary source
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}
theorem MissesColumn.all_late (v : MissesColumn k G S T a)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (w : NestedTrace k μ G E d) (r : NestedTrace k μ G T b)
    (hs : S ⊆ E) (hi : i ∈ T) (hb : b ≤ a) (hω : 0 < a)
    (u : CutLaw S i U) (hn : a ≤ n)
    (ht : HasTrueCofinality (frame (horizontalRow k (n+1)) U) (length τ)) :
    finStep (omegaStep (k i)) (n+1) ≤ τ := by
  by_contra! hl
  have hh := (h.short_hat_iff w.toTracePlateau hd (u.enlarge hs) (hω.trans_le hn) ht
    (fun t ht' => r.tail _ hi _ ((hb.trans hn).trans ht'))).mp hl
  apply u.ultra.1.not_eventually_false
  exact U.eventually_mono (U.eventually_and u.sites hh) fun j hj =>
    v i hi (j,n+1) ⟨hj.1.1,Or.inr (Nat.lt_succ_of_le hn)⟩ hj.2

theorem TerminalColumnPair.full_read (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (v : MissesColumn k G S T a) (hs : S ⊆ E) (hi : i ∈ T ∩ D)
    (ha : d ≤ a) (hb : b ≤ a) (hω : 0 < a)
    (u : CutLaw S i U) : FullRowsOn k U i a (p i) := by
  obtain ⟨_,x⟩ := z.left_read
  have ht := x.read z.left h (u.enlarge hs)
  refine ⟨ht,(z.exact h hi).2.1,fun n hn => ?_⟩
  obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := horizontalRow k (n+1))
    (fun j => rowArray_regular h.aleph (j,n+1)) u.ultra
  exact ⟨ν,z.left.toTracePlateau.pure_le_terminal h.aleph h.size h.system
    (u.enlarge hs) ht (ha.trans hn) hv,hv,v.all_late h hd z.left z.right hs hi.1 hb hω u hn hv⟩

end InfinitaryCombinatorics.PCF
