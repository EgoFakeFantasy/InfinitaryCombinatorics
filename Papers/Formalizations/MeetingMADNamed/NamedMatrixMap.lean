import Formalizations.MeetingMADNamed.NamedMatrixBase
import Mathlib.Data.Finset.Max

/-!
# The actual square-source reductions to the matrix ideals

The map reads the least vertex of each of the first relevant factors.
A reserve part of a square witness is used for every unspecified vertex
in that factor.  Hence a complete product of the selected minimum vertices
is really in the image of the original held square leaves.
-/

namespace Formalizations.MeetingMAD

open Set InfinitaryCombinatorics
open InfinitaryCombinatorics.SetIdeal

noncomputable section

def firstVertex (V : Finset ℕ) : ℕ :=
  if h : V.Nonempty then V.min' h else 0

def firstVertices (u : BoxTuple) : List ℕ := u.map firstVertex

theorem firstVertex_mem {V : Finset ℕ} (h : V.Nonempty) : firstVertex V ∈ V := by
  simp [firstVertex,h,Finset.min'_mem]

theorem firstVertex_eq_of_initial {V : Finset ℕ} {x : ℕ}
    (h : InitialPart {x} V) : firstVertex V = x := by
  have hx : x ∈ V := h.1 (by simp)
  have hn : V.Nonempty := ⟨x,hx⟩
  rw [firstVertex,dif_pos hn]
  apply (Finset.min'_eq_iff V hn x).2
  refine ⟨hx,fun y hy => ?_⟩
  by_cases hxy : y = x
  · simp [hxy]
  · exact (h.2 x (by simp) y (Finset.mem_sdiff.mpr ⟨hy,by simp [hxy]⟩)).le

theorem prefixMatch_firstVertices {t : List ℕ} {u : BoxTuple}
    (h : PrefixMatch (t.map (fun x => ({x} : Finset ℕ))) u) :
    (firstVertices u).take t.length = t := by
  induction t generalizing u with
  | nil => rfl
  | cons x t ih =>
    cases u with
    | nil => exact False.elim h
    | cons V u =>
      have hx := firstVertex_eq_of_initial h.1
      simp only [firstVertices,List.map_cons,List.length_cons,List.take_succ_cons,
        hx,List.cons.injEq,true_and]
      exact ih h.2

/-- The lower witness is a true product inside the usable pools.  Every
one of its tuples has an actual original leaf lifting it, with the
specified vertices as the first vertices of the original factors. -/
theorem square_product_lift {n m d : ℕ} {R : Set BoxTuple} {pools A B : BoxTuple}
    (hmn : m ≤ n) (hm : 0 < m) (hdm : d ≤ m)
    (hA : A.length = m) (hres : ReservePair m A B)
    (hunion : unionCoords A B = pools)
    (hcomp : CompleteBox (List.replicate m m) pools (prefixImage n m R)) :
    ∀ t, ListsIn t (A.take d) →
      ∃ leaf ∈ R ∩ SquareDomain n, (firstVertices leaf).take d = t := by
  intro t ht
  have hlen : t.length = d := by
    rw [ht.length_eq,List.length_take,hA,min_eq_left hdm]
  let q : BoxTuple := t.map (fun x => ({x} : Finset ℕ))
  have hq : q.length = d := by simp [q,hlen]
  have hcards : ∀ X ∈ q, X.card = 1 := by
    intro X hX
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hX
    simp
  have hsub : PartsSubset q (A.take q.length) := by
    rw [hq]
    exact ht.singleton_parts
  obtain ⟨v,hvSize,hvU,hmatch⟩ := reserve_extend hres (show 1 ≤ m by omega) hcards hsub
  have hv : BoxMember (List.replicate m m) pools v := by
    rw [hA] at hvSize
    rw [← hunion]
    exact ⟨hvSize,hvU⟩
  obtain ⟨leaf,hleaf,hvleaf⟩ := prefixImage_match hv.1 hmn (hcomp v hv)
  have he : (firstVertices leaf).take t.length = t :=
    prefixMatch_firstVertices (hmatch.trans hvleaf)
  rw [hlen] at he
  exact ⟨leaf,hleaf,he⟩

theorem squareFirstValues_length (p : SquarePoint) :
    (firstVertices p.val.2).length = p.val.1 := by
  simpa [firstVertices] using p.property.1

theorem squareFirstValues_bound (p : SquarePoint) :
    ∀ x ∈ firstVertices p.val.2, x < 2*p.val.1+1 := by
  intro x hx
  obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hx
  have hv := p.property.2 V hV
  by_cases h : V.Nonempty
  · have hx' := Finset.mem_range.mp (hv.2 (firstVertex_mem h))
    omega
  · simp [firstVertex,h]

/-- A concrete map to the fixed-r matrix source.  The early rows, if
there are any, use a legitimate all-zero tuple. -/
def squareToMatrix (r : ℕ) (p : SquarePoint) : MatrixPoint r := by
  let n := p.val.1
  by_cases h : r ≤ n
  · exact ⟨(2*n+1,(firstVertices p.val.2).take r),
      ⟨by rw [List.length_take,squareFirstValues_length,min_eq_left h],
        fun x hx => squareFirstValues_bound p x (List.mem_of_mem_take hx)⟩⟩
  · exact ⟨(2*n+1,List.replicate r 0),
      ⟨by simp,fun x hx => by have he := List.eq_of_mem_replicate hx; omega⟩⟩

theorem squareToMatrix_tag (r : ℕ) (p : SquarePoint) :
    (squareToMatrix r p).val.1 = 2*p.val.1+1 := by
  by_cases h : r ≤ p.val.1 <;> simp [squareToMatrix,h]

theorem squareToMatrix_tuple (r : ℕ) (p : SquarePoint) (h : r ≤ p.val.1) :
    (squareToMatrix r p).val.2 = (firstVertices p.val.2).take r := by
  simp [squareToMatrix,h]

theorem squareToMatrix_positive (r : ℕ) (S : Set SquarePoint)
    (hS : squareIdeal.Positive S) :
    (matrixIdeal r).Positive (squareToMatrix r '' S) := by
  intro hsmall
  change ∃ K : ℕ, ∀ n, ¬RegularTree r (K+1) (trace _ (squareToMatrix r '' S) n) at hsmall
  obtain ⟨K,hK⟩ := hsmall
  have hpos : SquarePositive (trace SquareDomain S) := (squarePositive_iff_not_small _).2 hS
  obtain ⟨n,hn,m,hm,hSquare⟩ := hpos (max K r) 0
  obtain ⟨pools,hp,hcomp⟩ := hSquare.2
  have hp' : PartsSizes (List.replicate m (2*m)) pools := by simpa using hp
  obtain ⟨A,B,hA,hres,hunion⟩ := square_reserve hp'
  have hsz := hres.usable_size
  rw [hA] at hsz
  have hpool : ∀ V ∈ A.take r, K+1 ≤ V.card := by
    intro V hV
    have hc := (partsSizes_replicate_iff _ _ _).1 hsz
    rw [hc.2 V (List.mem_of_mem_take hV)]
    omega
  apply hK (2*n+1)
  have hlen : (A.take r).length = r := by
    rw [List.length_take,hA,min_eq_left (show r ≤ m by omega)]
  suffices htree : RegularTree (A.take r).length (K+1)
      (trace (matrixDomain r) (squareToMatrix r '' S) (2*n+1)) by
    simpa only [hlen] using htree
  apply regularTree_of_product _ _ hpool
  intro t ht
  obtain ⟨leaf,hleaf,htup⟩ := square_product_lift hSquare.1 (by omega)
    (show r ≤ m by omega) hA hres hunion hcomp t ht
  let p : SquarePoint := ⟨(n,leaf),hleaf.2⟩
  have hpS : p ∈ S := hleaf.1.choose_spec
  let w := squareToMatrix r p
  have hwt : w.val.1 = 2*n+1 := squareToMatrix_tag r p
  have hwp : w.val.2 = t := (squareToMatrix_tuple r p (by
    change r ≤ n
    have := hSquare.1
    omega)).trans htup
  have hwe : w.val = (2*n+1,t) := Prod.ext hwt hwp
  have hlegal : t ∈ matrixDomain r (2*n+1) := by
    have h := w.property
    rw [hwe] at h
    exact h
  refine ⟨hlegal,?_⟩
  have he : (⟨(2*n+1,t),hlegal⟩ : MatrixPoint r) = w := Subtype.ext hwe.symm
  rw [he]
  exact ⟨p,hpS,rfl⟩

theorem matrix_katetov_square (r : ℕ) :
    SetIdeal.Katetov (matrixIdeal r) squareIdeal := by
  refine ⟨squareToMatrix r,?_⟩
  intro S hS
  by_contra h
  have hp := squareToMatrix_positive r (squareToMatrix r ⁻¹' S) h
  exact hp ((matrixIdeal r).subset_small hS (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := hx
    exact hp))

/-- The diagonal block at 2n+1 has depth 2n+1.  We preserve all n
actual minima and append only dummy zeros beyond those genuine factors. -/
def squareToMatrixOmega (p : SquarePoint) : MatrixOmegaPoint := by
  let n := p.val.1
  let t := firstVertices p.val.2 ++ List.replicate (n+1) 0
  refine ⟨(2*n+1,t),⟨?_,?_⟩⟩
  · change (firstVertices p.val.2 ++ List.replicate (n+1) 0).length = 2*n+1
    simp [squareFirstValues_length,n]
    omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact squareFirstValues_bound p x hx
    · have he := List.eq_of_mem_replicate hx
      omega

theorem squareToMatrixOmega_tag (p : SquarePoint) :
    (squareToMatrixOmega p).val.1 = 2*p.val.1+1 := rfl

theorem squareToMatrixOmega_prefix (p : SquarePoint) {d : ℕ} (hd : d ≤ p.val.1) :
    (squareToMatrixOmega p).val.2.take d = (firstVertices p.val.2).take d := by
  change (firstVertices p.val.2 ++ List.replicate (p.val.1+1) 0).take d = _
  exact List.take_append_of_le_length (by rw [squareFirstValues_length]; exact hd)

theorem squareToMatrixOmega_positive (S : Set SquarePoint) (hS : squareIdeal.Positive S) :
    matrixOmegaIdeal.Positive (squareToMatrixOmega '' S) := by
  intro hsmall
  change ∃ K : ℕ, ∀ n k, K < k → ¬HasMatrixDepth n k (trace _ (squareToMatrixOmega '' S) n) at hsmall
  obtain ⟨K,hK⟩ := hsmall
  have hpos : SquarePositive (trace SquareDomain S) := (squarePositive_iff_not_small _).2 hS
  obtain ⟨n,hn,m,hm,hSquare⟩ := hpos K 0
  obtain ⟨pools,hp,hcomp⟩ := hSquare.2
  have hp' : PartsSizes (List.replicate m (2*m)) pools := by simpa using hp
  obtain ⟨A,B,hA,hres,hunion⟩ := square_reserve hp'
  have hsz := hres.usable_size
  rw [hA] at hsz
  have hpool : ∀ V ∈ A, m ≤ V.card := by
    intro V hV
    rw [((partsSizes_replicate_iff _ _ _).1 hsz).2 V hV]
  apply hK (2*n+1) m hm
  refine ⟨by have := hSquare.1; omega,?_⟩
  have hlen : A.length = m := hA
  suffices htree : RegularTree A.length m
      (matrixPrefixImage (2*n+1) m (trace matrixOmegaDomain (squareToMatrixOmega '' S) (2*n+1))) by
    simpa only [hlen] using htree
  apply regularTree_of_product A m hpool
  intro t ht
  have ht' : ListsIn t (A.take m) := by rw [← hA,List.take_length]; exact ht
  obtain ⟨leaf,hleaf,htup⟩ := square_product_lift hSquare.1 (by omega)
    (Nat.le_refl m) hA hres hunion hcomp t ht'
  let p : SquarePoint := ⟨(n,leaf),hleaf.2⟩
  have hpS : p ∈ S := hleaf.1.choose_spec
  let w := squareToMatrixOmega p
  have hwt : w.val.1 = 2*n+1 := squareToMatrixOmega_tag p
  have hwp : w.val.2.take m = t := (squareToMatrixOmega_prefix p hSquare.1).trans htup
  let u := w.val.2
  have hlegal : u ∈ matrixOmegaDomain (2*n+1) := by
    have h := w.property
    rw [hwt] at h
    exact h
  refine ⟨u,⟨⟨hlegal,?_⟩,hlegal⟩,hwp⟩
  have he : (⟨(2*n+1,u),hlegal⟩ : MatrixOmegaPoint) = w :=
    Subtype.ext (Prod.ext hwt.symm rfl)
  rw [he]
  exact ⟨p,hpS,rfl⟩

theorem matrixOmega_katetov_square : SetIdeal.Katetov matrixOmegaIdeal squareIdeal := by
  refine ⟨squareToMatrixOmega,?_⟩
  intro S hS
  by_contra h
  have hp := squareToMatrixOmega_positive (squareToMatrixOmega ⁻¹' S) h
  exact hp (matrixOmegaIdeal.subset_small hS (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := hx
    exact hp))

end

end Formalizations.MeetingMAD



