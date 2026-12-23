import Formalizations.UniversalNull.GroveInstall

/-! Arbitrarily fine positive readings in a prescribed region. The
witness for both new open sets is obtained from one old point, keeping
its prefix, even if the corresponding fibres have empty interior. -/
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

theorem arranged_hit (θ : BoundedLatticeHom (GroveBA f) (pinnedGrove f F))
    (hθ : Arranges f hi s θ) (r : R) (q : Box (Point T))
    (x : Grove f) (h : x ∈ Grove.patch r q)
    (t : F → Label (Point T)) (rows : ∀ i, ∀ y ∈ cyl (c i), q.row y = (t i).val) :
    θ (region (Grove.patch_open r q)) ≠ ⊥ := by
  obtain ⟨v,hv⟩ := transfer_box s.pieces q
  let z := Grove.gather f x (fun i => put (c i) (fun _ => false))
  let y : Grove f := ⟨x.root,⟨fun w => x.tree.val (rekey s.d w)⟩,fun w => x.agree _⟩
  let p : FibreRow R T F := ⟨r,t⟩
  have hy : y ∈ Grove.patch r v := by
    refine ⟨h.1,fun w => ?_⟩
    rw [hv]
    exact h.2 _
  have hz : z ∈ p.block f := by
    refine ⟨h.1,fun i => ?_⟩
    change x.tree.val (put (c i) (fun _ => false)) ∈ (t i).val
    rw [← rows i _ (put_mem _ (fun _ => false))]
    exact h.2 _
  have n := (grove_rectangle f hi (Grove.patch_open r v) (p.block_open f)).mpr
    ⟨_,hy,_,hz,rfl⟩
  refine fun no => n (bot_unique ((hθ (Grove.patch_open r v) (p.block_open f)
    (Grove.patch_open r q) ?_).trans_eq no))
  intro w hw a ha e
  refine ⟨hw.1,fun j => ?_⟩
  change (s.w w.tree a.slot).val j ∈ q.row j
  by_cases m : j ∈ support c
  · obtain ⟨i,hi⟩ := mem_iUnion.mp m
    rw [s.pin _ _ i j hi,rows i j hi]
    exact ha.2 i
  obtain ⟨k,rfl⟩ := (show j ∈ range (rekey s.d) by rw [rekey_range,s.cover]; exact m)
  rw [s.rest,← hv]
  exact hw.2 _


variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

include hb in
theorem grove_possible
    (W : ∀ D : Table, Installed (Point T) (law b a) D.c)
    (θ : ∀ D : Table, BoundedLatticeHom (GroveBA f) (pinnedGrove f (Fin D.n)))
    (h : ∀ D, Arranges f hi (W D) (θ D)) :
    ForwardPossible (law b a) (fun D v => θ D v ≠ ⊥) := by
  rintro v hv _ ⟨ne,_,r,rfl⟩ ε pos
  obtain ⟨U,hU,⟨x,hx⟩,rfl⟩ := region_dense v hv
  obtain ⟨u,q,m,l⟩ := hU x hx
  obtain ⟨n,c,t,hn,hc,cov,mesh,rows⟩ := fine_table b a hb r ne q pos
  let D : Table := ⟨n,c,hn,hc⟩
  refine ⟨D,⟨cov.le,?_,mesh⟩,?_⟩
  · change law b a (support r \ support c) < ε
    simpa only [cov,sdiff_self,measure_empty] using pos
  exact fun e => arranged_hit f hi (W D) (θ D) (h D) u q x m t rows
    (bot_unique ((OrderHomClass.mono (θ D) (region_mono (Grove.patch_open u q) hU l)).trans_eq e))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
