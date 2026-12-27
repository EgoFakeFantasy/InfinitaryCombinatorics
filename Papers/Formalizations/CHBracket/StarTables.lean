import Formalizations.CHBracket.SharedControl
import Formalizations.CHBracket.Represent

/-!
# Tables of conditions and shared coordinate sets

Uniform representatives yield a common coordinate set by listing
the ground coordinates of each row. Conversely a common coordinate
set gives representatives using the transport of a fixed template.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
open Cardinal
variable {κ : Cardinal.{0}}

namespace Hull
variable {M : Hull κ} {I J : Type} [OrderBot (Stage κ)] [M.Prepared] [M.Arrays]

def Confined (t : I → M.Star) : Prop :=
  ∃ D : Set M.W, Covered D ∧ ∀ i, Controls (M.joined (t i)) D

theorem coords_of_rows {t : I → M.Star} (h : M.Represented (fun i => M.sample (t i))) :
    Confined t := by
  obtain ⟨v,hv,e⟩ := h
  let b (n : ℕ) (i : I) := M.listedAt (v i) (hv.good i) n
  have row (n : ℕ) : Covered (range (b n)) := by
    refine Covered.of_rows ((hv.map (g := fun p => listOf p n) (Prepared.lists (M := M) n)).rep.congr fun i => ?_)
    exact (M.proj_form (fun j => listOf (v i j) n)
      ((Prepared.stage _).mp (Prepared.lists n (hv.good i)))).mono fun _ u => u.symm
  refine ⟨_,covered_nat _ row,fun i => ?_⟩
  obtain ⟨p,a,r⟩ := M.up_control (v i) (hv.good i)
  have eq : M.joined (t i) = p := ((M.sample_rep _).congr (e i).symm).identical r
  rw [eq]
  apply a.enlarge
  rintro _ ⟨n,rfl⟩
  exact mem_iUnion.mpr ⟨n,⟨i,rfl⟩⟩

variable [M.Codes]

theorem rows_of_coords {D : Set M.W} {t : I → M.Star} (d : Covered D)
    (h : ∀ i, Controls (M.joined (t i)) D) : M.Represented (fun i => M.sample (t i)) := by
  choose a mem g using fun i => (h i).list
  choose r s eq using fun i => M.representative_on _ _ (g i)
  have loc : M.Represented (fun i j n => M.component j (a i n)) :=
    Represented.tuples (fun n => d.rows (fun i => a i n) (fun i => mem i n))
  have uv := (Codes.ground (M := M)).constants r
  have st := (Arrays.lists (M := M)).constants s
  have pair := uv.map₂ (g := Prod.mk) st (Codes.product (M := M))
  exact (pair.rep.map₂ (g := fun u => relocate u.1 u.2) loc (Codes.applyList (M := M))).congr
    (fun i => (eq i).unique (M.sample_rep _))

theorem confined_iff (t : I → M.Star) :
    Confined t ↔ M.Represented (fun i => M.sample (t i)) :=
  ⟨fun ⟨_,d,e⟩ => rows_of_coords d e,coords_of_rows⟩

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
