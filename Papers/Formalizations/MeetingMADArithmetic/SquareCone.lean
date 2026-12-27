import Formalizations.MeetingMADArithmetic.ConeEscape
import Formalizations.MeetingMAD.PositiveDiagonal

namespace Formalizations.MeetingMADArithmetic

open Set
open Formalizations.MeetingMAD

universe v
variable {P : Type v} [Preorder P]

/-- The complete fixed-signature box receiver transfers the CH-free
finite-clique cone escape, not just internally directed escape. -/
theorem mixed_box_cone_escape (ks : List ℕ) (hks : 0 < ks.sum)
    (R : Bank BoxTuple) (hR : BoxPositive ks R)
    (hc : ChainUpper P) (Φ : P → Bank BoxTuple)
    (hm : ∀ a b, a ≤ b → TailSubset (Φ a) (Φ b)) (p : P)
    (hs : ∀ q, p ≤ q → BoxSmall ks (Φ q)) :
    ∃ q, p ≤ q ∧ ∃ T, (∀ n, T n ⊆ R n) ∧ BoxPositive ks T ∧
      ∀ u, q ≤ u → TailDisjoint T (Φ u) := by
  classical
  choose row hrow size hsize pools hpools hcomplete using hR
  let idx : ℕ → ℕ := Nat.rec (row 0 0) (fun j v => row (j+1) (v+1))
  let arg : ℕ → ℕ := fun j => match j with
    | 0 => 0
    | i+1 => idx i + 1
  have hidx (j : ℕ) : idx j = row j (arg j) := by cases j <;> rfl
  have hstrict : StrictMono idx := strictMono_nat_of_lt_succ (fun j => by
    rw [hidx (j+1)]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (hrow (j+1) (arg (j+1))))
  let k := fun j => size j (arg j)
  let U := fun j => pools j (arg j)
  have hk (j : ℕ) : j < k j := hsize j (arg j)
  have hU (j : ℕ) : PartsSizes (List.replicate ks.length (k j)) (U j) := hpools j (arg j)
  have hRU (j : ℕ) : CompleteBox ks (U j) (R (idx j)) := by
    rw [hidx]
    exact hcomplete j (arg j)
  choose fs hfs using (fun j => exists_coordMaps ks (U j) (k j) (k j) le_rfl (hU j))
  let V : VertexBank := fun j => Finset.range (k j)
  let g : ℕ → Finset ℕ → BoxTuple := fun j => groupedMap ks (fs j)
  let φ : P → Bank (Finset ℕ) := fun q j =>
    { e ∈ edgeDomain ks.sum (V j) | g j e ∈ Φ q (idx j) }
  have hmono : ∀ a b, a ≤ b → TailSubset (φ a) (φ b) := by
    intro a b hab
    obtain ⟨N,hN⟩ := hm a b hab
    exact ⟨N,fun j hj e he => ⟨he.1,hN (idx j) (hj.trans (hstrict.id_le j)) he.2⟩⟩
  have hgV : Growing V := by
    intro K N
    let j := max K N
    refine ⟨j,le_max_right _ _,?_⟩
    change K < (Finset.range (k j)).card
    rw [Finset.card_range]
    exact lt_of_le_of_lt (le_max_left _ _) (hk j)
  have hsmall : ∀ q, p ≤ q → Small (fun j => cliqueRank ks.sum (V j)) (φ q) := by
    intro q hq
    obtain ⟨K,N,hN⟩ := hs q hq
    refine ⟨ks.length*(K+1),N,fun j hj => ?_⟩
    apply cliqueRank_le_iff.mpr
    intro X hXV hX
    by_contra! hcard
    obtain ⟨p,hp,hbox⟩ := groupedMap_box ks (fs j) X (hfs j).length_eq (K+1) (by omega)
    apply hN (idx j) (hj.trans (hstrict.id_le j)) (K+1) (by omega)
    refine ⟨p,hp,fun t ht => ?_⟩
    obtain ⟨e,he,rfl⟩ := hbox t ht
    exact (hX e he.1 he.2).2
  obtain ⟨q,hpq,S,hS,hpos,hdis⟩ := cone_escape_of_no_survival
    (D := fun j => edgeDomain ks.sum (V j))
    (r := fun j => cliqueRank ks.sum (V j))
    (fun j _ _ h => cliqueRank_mono (Finset.Subset.refl _) h)
    hc φ hmono p hsmall (fun c => clique_no_survival ks.sum hks V hgV c)
  let T : Bank BoxTuple := fun n => {t | ∃ j, idx j = n ∧ t ∈ g j '' S j}
  refine ⟨q,hpq,T,?_,?_,?_⟩
  · intro n t ht
    obtain ⟨j,rfl,e,he,rfl⟩ := ht
    exact hRU j _ (groupedMap_member (hfs j) (hS j he))
  · intro K N
    obtain ⟨j,hj,hbig⟩ := hpos (ks.length*(K+1)) N
    change ks.length*(K+1) < cliqueRank ks.sum (V j) (S j) at hbig
    obtain ⟨X,hXV,hX,hcard⟩ := exists_cliqueRank_witness (lt_of_le_of_lt (Nat.zero_le _) hbig)
    obtain ⟨p,hp,hbox⟩ := groupedMap_box ks (fs j) X (hfs j).length_eq (K+1) (by omega)
    refine ⟨idx j,hj.trans (hstrict.id_le j),K+1,by omega,p,hp,?_⟩
    intro t ht
    obtain ⟨e,he,rfl⟩ := hbox t ht
    exact ⟨j,rfl,e,hX e he.1 he.2,rfl⟩
  · intro u hu
    obtain ⟨N,hN⟩ := hdis u hu
    refine ⟨idx N,fun n hn => Set.disjoint_left.mpr ?_⟩
    intro t ht hAt
    obtain ⟨j,rfl,e,he,rfl⟩ := ht
    have hj : N ≤ j := by
      by_contra! hh
      exact not_lt_of_ge hn (hstrict hh)
    exact Set.disjoint_left.mp (hN j hj) he ⟨hS j he,hAt⟩

/-- Uniform stronger cone, finite prefix reduction, and literal reserve
lift. Exactly the diagonal square receiver, now for chain-closed cones. -/
theorem square_cone_escape (R : Bank BoxTuple) (hR : SquarePositive R)
    (hc : ChainUpper P) (Φ : P → Bank BoxTuple)
    (hm : ∀ a b, a ≤ b → TailSubset (Φ a) (Φ b)) (p : P)
    (hs : ∀ q, p ≤ q → SquareSmall (Φ q)) :
    ∃ q, p ≤ q ∧ ∃ S, (∀ n, S n ⊆ R n ∩ SquareDomain n) ∧ SquarePositive S ∧
      ∀ u, q ≤ u → TailDisjoint S (Φ u) := by
  classical
  obtain ⟨p',hpp',M,hM⟩ := square_cone_uniform_cap hc Φ hm p hs
  let d := M+1
  have hd : 0 < d := by dsimp [d]; omega
  choose row hrow m hm' hmSquare using hR
  let idx : ℕ → ℕ := Nat.rec (row d 0) (fun j v => row (2*(j+1)+d) (v+1))
  let threshold : ℕ → ℕ := fun j => 2*j+d
  let arg : ℕ → ℕ := fun j => match j with
    | 0 => 0
    | i+1 => idx i + 1
  have hidx (j : ℕ) : idx j = row (threshold j) (arg j) := by
    cases j <;> simp [idx,threshold,arg]
  have hstrict : StrictMono idx := strictMono_nat_of_lt_succ (fun j => by
    rw [hidx (j+1)]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (hrow _ _))
  let k := fun j => m (threshold j) (arg j)
  have hk (j : ℕ) : 2*j+d < k j := hm' _ _
  have hSquare (j : ℕ) : HasSquare (idx j) (k j) (R (idx j)) := by
    rw [hidx]
    exact hmSquare _ _
  have hkn (j : ℕ) : k j ≤ idx j := (hSquare j).1
  have hWitness (j : ℕ) :
      ∃ pools, PartsSizes (List.replicate (k j) (2*k j)) pools ∧
        CompleteBox (List.replicate (k j) (k j)) pools (prefixImage (idx j) (k j) (R (idx j))) := by
    simpa only [HasBox,List.length_replicate] using (hSquare j).2
  choose pools hp hcomplete using hWitness
  choose A B hA hres hunion using (fun j => square_reserve (hp j))
  let G : Bank BoxTuple := fun j => {t | BoxMember (List.replicate d d) ((A j).take d) t}
  have hG : BoxPositive (List.replicate d d) G := by
    intro K N
    let j := max K N
    have hsz : PartsSizes (List.replicate (k j) (k j)) (A j) := by
      have hsz := (hres j).usable_size
      rwa [hA j] at hsz
    refine ⟨j,le_max_right _ _,k j,by have := hk j; dsimp [j] at *; omega,(A j).take d,?_,?_⟩
    · simpa only [List.length_replicate] using partsSizes_take hsz (show d ≤ k j by have := hk j; omega)
    · exact fun t ht => ht
  let ψ : P → Bank BoxTuple := fun q j => prefixImage (idx j) d (Φ q (idx j))
  have hmono : ∀ a b, a ≤ b → TailSubset (ψ a) (ψ b) := by
    intro a b hab
    obtain ⟨N,hN⟩ := hm a b hab
    exact ⟨N,fun j hj => Set.image_mono (Set.inter_subset_inter_left _
      (hN (idx j) (hj.trans (hstrict.id_le j))))⟩
  have hsmall : ∀ q, p' ≤ q → BoxSmall (List.replicate d d) (ψ q) := by
    intro q hq
    obtain ⟨K,N,hN⟩ := squareSmall_projection (hM q hq) (show M < d by omega)
    exact ⟨K,N,fun j hj l hl => hN (idx j) (hj.trans (hstrict.id_le j)) l hl⟩
  have hsig : 0 < (List.replicate d d).sum := by simp [List.sum_replicate]
  obtain ⟨q,hp'q,T,hT,hTpos,hTdis⟩ :=
    mixed_box_cone_escape _ hsig G hG hc ψ hmono p' hsmall
  let S : Bank BoxTuple := fun n =>
    {leaf ∈ R n ∩ SquareDomain n | ∃ j, idx j = n ∧ truncTuple d d leaf ∈ T j}
  refine ⟨q,hpp'.trans hp'q,S,fun n leaf hl => hl.1,?_,?_⟩
  · intro K N
    let h := max (K+1) d
    obtain ⟨j,hj,b,hb,hbox⟩ := hTpos (2*h) (max N h)
    obtain ⟨p,hp',hpT⟩ := hbox
    have hp'' : PartsSizes (List.replicate d b) p := by
      simpa only [List.length_replicate] using hp'
    have hLift := selected_square_lift hd (show d ≤ h by dsimp [h]; omega)
      (show 2*h ≤ k j by have := hk j; omega) (hkn j) (show 2*h ≤ b by omega)
      (hA j) (hres j) (hunion j) (hcomplete j) hp'' hpT
      (fun t ht => hT j ht)
    refine ⟨idx j,(show N ≤ j by omega).trans (hstrict.id_le j),h,by dsimp [h]; omega,?_⟩
    exact hLift.mono (fun leaf hl => ⟨hl.1,j,rfl,hl.2⟩)
  · intro u hu
    obtain ⟨N,hN⟩ := hTdis u hu
    refine ⟨idx N,fun n hn => Set.disjoint_left.mpr ?_⟩
    intro leaf hl hQleaf
    obtain ⟨hleaf,j,rfl,htrunc⟩ := hl
    have hj : N ≤ j := by
      by_contra! hh
      exact not_lt_of_ge hn (hstrict hh)
    exact Set.disjoint_left.mp (hN j hj) htrunc ⟨leaf,⟨hQleaf,hleaf.2⟩,rfl⟩

/-- The same physical cone escape on the actual tagged square carrier. -/
theorem actual_square_cone_escape (R : Set SquarePoint)
    (hR : ¬squareIdeal.Small (fun x => x ∈ R))
    (hc : ChainUpper P) (Φ : P → Set SquarePoint)
    (hm : ∀ a b, a ≤ b → (Φ a \ Φ b).Finite) (p : P)
    (hs : ∀ q, p ≤ q → squareIdeal.Small (fun x => x ∈ Φ q)) :
    ∃ q, p ≤ q ∧ ∃ S ⊆ R, ¬squareIdeal.Small (fun x => x ∈ S) ∧
      ∀ u, q ≤ u → (S ∩ Φ u).Finite := by
  obtain ⟨q,hpq,T,hT,hpos,hdis⟩ := square_cone_escape (trace SquareDomain R)
    ((squarePositive_iff_not_small _).2 hR) hc (fun q => trace SquareDomain (Φ q))
    (fun a b hab => (tailSubset_trace_iff squareDomain_finite _ _).2 (hm a b hab))
    p (fun q hq => hs q hq)
  let S := assemble SquareDomain T
  have hEq : trace SquareDomain S = T := trace_assemble (fun n x hx => (hT n hx).2)
  refine ⟨q,hpq,S,?_,?_,?_⟩
  · intro x hx
    exact (hT x.val.1 hx).1.choose_spec
  · change ¬SquareSmall (trace SquareDomain S)
    rw [hEq]
    exact (squarePositive_iff_not_small _).1 hpos
  · intro u hu
    apply (tailDisjoint_trace_iff squareDomain_finite S (Φ u)).1
    rw [hEq]
    exact hdis u hu

end Formalizations.MeetingMADArithmetic

