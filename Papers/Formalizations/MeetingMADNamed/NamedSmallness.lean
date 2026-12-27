import Formalizations.MeetingMADNamed.NamedFiniteBorel
import Formalizations.MeetingMADNamed.NamedSolecki

/-!
# Admissibility and tallness of the actual named finite sources
-/

namespace Formalizations.MeetingMAD

open Set InfinitaryCombinatorics
open InfinitaryCombinatorics.SetIdeal

universe u

/-- Any infinite subset of an actual disjoint finite carrier admits an
infinite subset having at most one point per row. -/
theorem infinite_tagged_sparse {α : Type u} {D : Bank α}
    (hD : ∀ n, (D n).Finite) (S : Set (Tagged D)) (hS : S.Infinite) :
    ∃ T ⊆ S, T.Infinite ∧ ∀ n a b, a ∈ trace D T n → b ∈ trace D T n → a = b := by
  classical
  have hex (N : ℕ) : ∃ p ∈ S, N ≤ p.val.1 := by
    by_contra! h
    exact hS ((finite_tag_prefix hD N).subset (fun p hp => h p hp))
  choose p hp hpr using hex
  let z : ℕ → Tagged D := Nat.rec (p 0) (fun _ q => p (q.val.1+1))
  have hstrict : StrictMono (fun j => (z j).val.1) :=
    strictMono_nat_of_lt_succ (fun j => lt_of_lt_of_le (Nat.lt_succ_self _) (hpr _))
  have hinj : Function.Injective z := fun i j h => hstrict.injective
    (congrArg (fun q : Tagged D => q.val.1) h)
  have hz (j : ℕ) : z j ∈ S := by cases j <;> exact hp _
  refine ⟨Set.range z,fun x hx => by obtain ⟨j,rfl⟩ := hx; exact hz j,
    Set.infinite_range_of_injective hinj,?_⟩
  intro n a b ha hb
  obtain ⟨haD,j,hja⟩ := ha
  obtain ⟨hbD,k,hkb⟩ := hb
  have htag := (congrArg (fun x : Tagged D => x.val.1) hja).trans
    (congrArg (fun x : Tagged D => x.val.1) hkb).symm
  have hjk := hstrict.injective htag
  subst k
  exact congrArg (fun x : Tagged D => x.val.2) (hja.symm.trans hkb)

theorem cliqueRank_single_bound (r : ℕ) (hr : 0 < r) (V : Finset ℕ) (H : Set (Finset ℕ))
    (hH : ∀ e f, e ∈ H → f ∈ H → e = f) : cliqueRank r V H ≤ r := by
  classical
  apply cliqueRank_le_iff.mpr
  intro U hUV hcl
  by_contra! h
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  have hcard := Finset.card_erase_add_one hx
  obtain ⟨e,he,hec⟩ := Finset.exists_subset_card_eq (show r ≤ (U.erase x).card by omega)
  obtain ⟨f,hf,hfc⟩ := Finset.exists_subset_card_eq (show r-1 ≤ (U.erase x).card by omega)
  have hxn : x ∉ f := fun hh => Finset.notMem_erase _ _ (hf hh)
  have hxf : (insert x f).card = r := by rw [Finset.card_insert_of_notMem hxn,hfc]; omega
  have heH := hcl e (he.trans (Finset.erase_subset _ _)) hec
  have hfH := hcl (insert x f) (Finset.insert_subset hx (hf.trans (Finset.erase_subset _ _))) hxf
  have heq := hH e (insert x f) heH hfH
  have hex : x ∈ e := by rw [heq]; simp
  exact Finset.notMem_erase _ _ (he hex)

theorem krIdeal_tall (r : ℕ) (hr : 0 < r) : (krIdeal r).Tall := by
  intro S hS
  obtain ⟨T,hTS,hT,hSparse⟩ := infinite_tagged_sparse (krDomain_finite r) S hS
  refine ⟨T,hTS,hT,?_⟩
  exact ⟨r,0,fun n _ => cliqueRank_single_bound r hr _ _ (hSparse n)⟩

theorem RegularTree.width_le_domain {r k n : ℕ} {X : Set (List ℕ)}
    (h : RegularTree r k X) (hr : 0 < r) (hk : 0 < k)
    (hX : X ⊆ matrixDomain r n) : k ≤ n := by
  cases r with
  | zero => omega
  | succ r =>
    obtain ⟨U,hU,hregs⟩ := h
    have hsub : U ⊆ Finset.range n := by
      intro i hi
      obtain ⟨t,ht⟩ := (hregs i hi).nonempty hk
      exact Finset.mem_range.mpr ((hX ht).2 i (by simp))
    have hcard := Finset.card_le_card hsub
    simpa [hU] using hcard

theorem regularTree_sparse_bound {r k : ℕ} (hr : 0 < r) (hk : 1 < k)
    {X : Set (List ℕ)} (hX : ∀ a b, a ∈ X → b ∈ X → a = b) :
    ¬RegularTree r k X := by
  intro h
  cases r with
  | zero => omega
  | succ r =>
    obtain ⟨U,hU,hreg⟩ := h
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1 < U.card by rwa [hU])
    obtain ⟨t,ht⟩ := (hreg i hi).nonempty (by omega)
    obtain ⟨s,hs⟩ := (hreg j hj).nonempty (by omega)
    exact hij (List.cons.inj (hX (i::t) (j::s) ht hs)).1

theorem matrixIdeal_finite (r : ℕ) (hr : 0 < r) {S : Set (MatrixPoint r)} (hS : S.Finite) :
    (matrixIdeal r).Small (· ∈ S) := by
  obtain ⟨N,hN⟩ := finite_trace_empty hS
  refine ⟨N,fun n h => ?_⟩
  by_cases hn : N ≤ n
  · change RegularTree r (N+1) (trace (matrixDomain r) S n) at h
    rw [hN n hn] at h
    exact Set.not_nonempty_empty (h.nonempty (by omega))
  · have hbound := h.width_le_domain hr (by omega) (trace_admissible _ _ n)
    omega

theorem matrixIdeal_tall (r : ℕ) (hr : 0 < r) : (matrixIdeal r).Tall := by
  intro S hS
  obtain ⟨T,hTS,hT,hSparse⟩ := infinite_tagged_sparse (matrixDomain_finite r) S hS
  exact ⟨T,hTS,hT,1,fun n => regularTree_sparse_bound hr (by decide : 1 < 1+1) (hSparse n)⟩

theorem matrixOmegaIdeal_finite {S : Set MatrixOmegaPoint} (hS : S.Finite) :
    matrixOmegaIdeal.Small (· ∈ S) := by
  obtain ⟨N,hN⟩ := finite_trace_empty hS
  refine ⟨N,fun n k hk h => ?_⟩
  by_cases hn : N ≤ n
  · have he : matrixPrefixImage n k (trace _ S n) = ∅ := by simp [matrixPrefixImage,hN n hn]
    have hreg := h.2
    change RegularTree k k (matrixPrefixImage n k (trace matrixOmegaDomain S n)) at hreg
    rw [he] at hreg
    exact Set.not_nonempty_empty (hreg.nonempty (by omega))
  · have hkn := h.1
    omega

theorem matrixOmegaIdeal_tall : matrixOmegaIdeal.Tall := by
  intro S hS
  obtain ⟨T,hTS,hT,hSparse⟩ := infinite_tagged_sparse (fun n => matrixDomain_finite n n) S hS
  refine ⟨T,hTS,hT,1,fun n k hk h => ?_⟩
  have hSparse' : ∀ a b, a ∈ matrixPrefixImage n k (trace _ T n) → b ∈ matrixPrefixImage n k (trace _ T n) → a = b := by
    rintro a b ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    rw [hSparse n u v hu.1 hv.1]
  exact regularTree_sparse_bound (by omega) hk hSparse' h.2

theorem edFinIdeal_finite {S : Set EDFinPoint} (hS : S.Finite) :
    edFinIdeal.Small (· ∈ S) := by
  have h := krIdeal_finite 1 (hS.image edToKr)
  have he : edToKr ⁻¹' (edToKr '' S) = S :=
    Set.preimage_image_eq _ edFinEquivKrOne.injective
  have h' := (krOne_small_iff_edFin_preimage _).1 h
  rwa [he] at h'

theorem edFinIdeal_tall : edFinIdeal.Tall := by
  intro S hS
  obtain ⟨T,hTS,hT,hSparse⟩ := infinite_tagged_sparse (fun n => (Finset.range (n+1)).finite_toSet) S hS
  refine ⟨T,hTS,hT,1,fun n => ?_⟩
  by_cases hE : (trace edFinDomain T n).Nonempty
  · obtain ⟨x,hx⟩ := hE
    have hsub : trace edFinDomain T n ⊆ {x} := fun y hy => hSparse n y x hy hx
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
  · have he := Set.not_nonempty_iff_eq_empty.mp hE
    change (trace edFinDomain T n).ncard ≤ 1
    simp [he]

theorem halfClopen_nonempty (C : HalfClopen) : C.val.Nonempty := by
  classical
  obtain ⟨n,T,hT,hC⟩ := C.property
  have hp : 0 < 2^n := by positivity
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  let x : CantorPoint := fun k => if hk : k < n then z ⟨k,hk⟩ else false
  refine ⟨x,?_⟩
  rw [hC]
  have he : (fun i : Fin n => x i.val) = z := by funext i; simp [x,i.isLt]
  change (fun i : Fin n => x i.val) ∈ T
  rwa [he]

theorem soleckiIdeal_finite {S : Set HalfClopen} (hS : S.Finite) :
    soleckiIdeal.Small (· ∈ S) := by
  let x (C : HalfClopen) := Classical.choose (halfClopen_nonempty C)
  refine ⟨x '' S,hS.image x,fun C hC => ?_⟩
  exact ⟨x C,Set.mem_image_of_mem _ hC,Classical.choose_spec (halfClopen_nonempty C)⟩

end Formalizations.MeetingMAD



