import Formalizations.UniversalNull.GrovePositive

/-! Installation is continuous on matching pairs, and arbitrary label
tests can be decided inside the fibre of a prescribed root. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open Relative
variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T)
variable (hi : Function.Injective f)

open Birth
variable {F : Type} [Fintype F] {ν : Measure Input} {c : F → Cell}
    (s : Installed (Point T) ν c)

theorem arranged_open (x : Grove f) (z : FibrePoint f F) (e : x.root = z.root)
    {W : Set (Grove f)} (hW : IsOpen W) (hw : arranged f s x z e ∈ W) :
    ∃ U : Set (Grove f), ∃ V : Set (FibrePoint f F), IsOpen U ∧ IsOpen V ∧
      x ∈ U ∧ z ∈ V ∧ ∀ y ∈ U, ∀ l ∈ V, ∀ d, arranged f s y l d ∈ W := by
  obtain ⟨r,b,⟨hr,hb⟩,inc⟩ := hW _ hw
  change s.w x.tree z.slot ∈ b.region at hb
  obtain ⟨v,hv⟩ := transfer_box s.pieces b
  have vx : x.tree ∈ v.region := by
    intro y
    rw [hv,← s.rest x.tree z.slot y]
    exact hb _
  choose n d t cov _ rows using fun i => partition b (c i)
  let p : FibreRow R T F := ⟨⊤,fun i => ⟨⋂ j, (t i j).val,
    isClopen_iInter_of_finite fun j => (t i j).property⟩⟩
  have ha (i) : z.slot i ∈ (p.slot i).val := by
    refine mem_iInter.mpr fun j => ?_
    let y := put (d i j) (fun _ => false)
    have hd : y ∈ cyl (d i j) := put_mem _ _
    have hc : y ∈ cyl (c i) := (cov i) ▸ mem_iUnion.mpr ⟨j,hd⟩
    rw [← rows i j y hd,← s.pin x.tree z.slot i y hc]
    exact hb _
  refine ⟨_,_,Grove.patch_open r v,p.block_open f,⟨hr,vx⟩,⟨by simp [p],ha⟩,?_⟩
  intro y hy l hl a
  refine inc ⟨hy.1,fun w => ?_⟩
  change (s.w y.tree l.slot).val w ∈ b.row w
  by_cases wc : w ∈ support c
  · obtain ⟨i,hi⟩ := mem_iUnion.mp wc
    obtain ⟨j,hj⟩ := mem_iUnion.mp ((cov i).symm ▸ hi : w ∈ ⋃ j, cyl (d i j))
    rw [rows i j w hj,s.pin y.tree l.slot i w hi]
    exact mem_iInter.mp (hl.2 i) j
  obtain ⟨r,rfl⟩ := (show w ∈ range (rekey s.d) by rw [rekey_range,s.cover]; exact wc)
  rw [s.rest,← hv]
  exact hy.2 r

theorem fibre_decides {J : Type} [Countable J] (t : J → Label (Point T))
    {U : Set (Grove f)} (h : IsOpen U) (x : Grove f) (hx : x ∈ U) :
    ∃ y ∈ U, y.root = x.root ∧ ∀ j w, seen y.tree w (t j) ↔ y.tree.val w ∈ (t j).val := by
  let r := x.root
  letI : Nonempty (LabelFibre f r) := ⟨⟨_,x.agree (0,fun _ => false)⟩⟩
  let v : J → Label (LabelFibre f r) :=
    fun j => ⟨_,(t j).property.preimage continuous_subtype_val⟩
  obtain ⟨a,ha⟩ := Grove.at_surj f x (r := r) rfl
  have m : a ∈ Grove.atRoot f r ⁻¹' U := show Grove.atRoot f r a ∈ U by rwa [ha]
  obtain ⟨w,n,g⟩ := (dense_of_mem_residual (eventually_countable_forall.mpr
    fun j => seen_decides (v j))).inter_open_nonempty _ (h.preimage (Grove.at_cont f r)) ⟨a,m⟩
  exact ⟨Grove.atRoot f r w,n,rfl,g⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
