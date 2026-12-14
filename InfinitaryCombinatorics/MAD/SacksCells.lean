import InfinitaryCombinatorics.Forcing.SacksCodes
import InfinitaryCombinatorics.Forcing.IdealNames

/-! Basic relative cylinders of a Sacks condition, for simultaneous positive
set names. A finite Boolean cover by deciding conditions suffices; we do not
assume that their point sets form a partition. -/
namespace InfinitaryCombinatorics.Forcing.Sacks
open Set Invariants

def patch (l : List Bool) := {x : Space | PiNat.res x l.length = l}

/-- Countably many nonempty basic open pieces of q, not a dense subset
of the Sacks order below q. -/
abbrev Cell (q : Poset) := {l : List Bool // (patch l ∩ q.val).Nonempty}

namespace Cell
variable {q : Poset}

theorem clopen (u : Cell q) : IsClopen (patch u.val) := by
  obtain ⟨x,hx,_⟩ := u.property
  have eq : PiNat.cylinder x u.val.length = patch u.val := by
    rw [PiNat.cylinder_eq_res,show PiNat.res x u.val.length = u.val from hx]
    rfl
  rw [← eq]
  exact ⟨by rw [PiNat.cylinder_eq_pi]; exact isClosed_set_pi (fun _ _ => isClosed_singleton),
    PiNat.isOpen_cylinder _ _ _⟩

def cond (u : Cell q) : Poset :=
  ⟨patch u.val ∩ q.val,⟨u.clopen.1.inter q.property.1.closed,
    q.property.1.acc.open_inter u.clopen.2⟩,u.property⟩

theorem sub (u : Cell q) : u.cond ≤ q := inter_subset_right

theorem inside {x : Space} {U : Set Space} (hx : x ∈ q.val) (ho : IsOpen U) (hu : x ∈ U) :
    ∃ u : Cell q, x ∈ u.cond.val ∧ u.cond.val ⊆ U := by
  obtain ⟨n,h⟩ := Cichon.cylinder_inside ho hu
  have eq : patch (PiNat.res x n) = PiNat.cylinder x n := by
    rw [PiNat.cylinder_eq_res]
    simp only [patch,PiNat.res_length]
  have hm : x ∈ patch (PiNat.res x n) := eq.symm ▸ PiNat.self_mem_cylinder _ _
  exact ⟨⟨_,x,hm,hx⟩,⟨hm,hx⟩,fun _ hy => h (eq ▸ hy.1)⟩

theorem inhabited (q : Poset) : Nonempty (Cell q) := by
  obtain ⟨x,hx⟩ := q.property.2
  obtain ⟨u,_⟩ := inside hx isOpen_univ (mem_univ _)
  exact ⟨u⟩

theorem fork (u : Cell q) :
    ∃ c : Bool → Cell q, (∀ i, (c i).cond ≤ u.cond) ∧
      Disjoint (c false).cond.val (c true).cond.val := by
  obtain ⟨x,hx⟩ := u.property
  obtain ⟨y,hy,ne⟩ : ∃ y ∈ u.cond.val, y ≠ x := by
    by_contra! h
    exact uncountable u.cond ((countable_singleton x).mono (fun y hm => h y hm))
  obtain ⟨n,hn⟩ := not_forall.mp (mt funext ne)
  have refineAt (z : Space) (hz : z ∈ u.cond.val) :
      ∃ v : Cell q, v.cond ≤ u.cond ∧ ∀ r ∈ v.cond.val, r n = z n := by
    have op : IsOpen {r : Space | r n = z n} :=
      (isOpen_discrete ({z n} : Set Bool)).preimage (show Continuous (fun r : Space => r n) from continuous_apply n)
    obtain ⟨v,_,hs⟩ := inside (q := q) hz.2 (u.clopen.2.inter op) ⟨hz.1,rfl⟩
    exact ⟨v,fun _ h => ⟨(hs h).1,h.2⟩,fun _ h => (hs h).2⟩
  obtain ⟨a,ha,ax⟩ := refineAt x hx
  obtain ⟨b,hb,by'⟩ := refineAt y hy
  refine ⟨fun i => if i then b else a,by rintro (_|_); exact ha; exact hb,?_⟩
  exact disjoint_left.mpr fun _ hz hw => hn ((by' _ hw).symm.trans (ax _ hz))

/-- A positive possibility below a basic cell can be made certain on
a smaller *basic cell* if this digit has a finite deciding cover. -/
theorem decide {I : Type} [Finite I] (u : Cell q) (b : Algebra) (p : I → Poset)
    (cov : cone q ≤ ⨆ i, cone (p i)) (dec : ∀ i, cone (p i) ≤ b ∨ cone (p i) ≤ bᶜ)
    (pos : cone u.cond ⊓ b ≠ ⊥) :
    ∃ v : Cell q, v.cond ≤ u.cond ∧ cone v.cond ≤ b := by
  classical
  let J := {i : I // cone (p i) ≤ bᶜ}
  let F := ⋃ j : J, (p j.val).val
  have cl : IsClosed F := isClosed_iUnion_of_finite fun j : J => (p j.val).property.1.closed
  have notCover : ¬ u.cond.val ⊆ F := by
    intro he
    have h : cone u.cond ≤ bᶜ :=
      (cover (v := fun j : J => p j.val) he).trans (iSup_le fun j => j.property)
    exact pos (disjoint_iff.mp (le_compl_iff_disjoint_right.mp h))
  obtain ⟨x,hx,hn⟩ := not_subset.mp notCover
  obtain ⟨v,_,hs⟩ := inside (q := q) hx.2 (u.clopen.2.inter cl.isOpen_compl) ⟨hx.1,hn⟩
  refine ⟨v,fun _ h => ⟨(hs h).1,h.2⟩,?_⟩
  have hcov : cone v.cond ≤ ⨆ i, cone (p i) := (cone_mono v.sub).trans cov
  rw [← inf_eq_left.mpr hcov,inf_iSup_eq]
  refine iSup_le fun i => ?_
  rcases dec i with h | h
  · exact inf_le_right.trans h
  by_contra bad
  obtain ⟨r,hr,hi⟩ := cone_compat.mp
    (show cone v.cond ⊓ cone (p i) ≠ ⊥ from fun e => bad (e.le.trans bot_le))
  obtain ⟨z,hz⟩ := r.property.2
  exact (hs (hr hz)).2 (mem_iUnion.mpr ⟨⟨i,h⟩,hi hz⟩)

end Cell

/-- Read countably many Boolean tests simultaneously in the countable
relative topology needed to apply ground-model tightness. -/
theorem cell_reading (p : Poset) (v : ℕ → Algebra) :
    ∃ q ≤ p, ∀ (u : Cell q) n, cone u.cond ⊓ v n ≠ ⊥ →
      ∃ w : Cell q, w.cond ≤ u.cond ∧ cone w.cond ≤ v n := by
  let d (n) (a : Bool) := if a then v n else (v n)ᶜ
  have step (n) (r : Poset) : ∃ t ≤ r, cone t ≤ v n ∨ cone t ≤ (v n)ᶜ := by
    have cov : cone r ≤ ⨆ a, d n a := by
      rw [iSup_bool_eq]
      simp [d]
    obtain ⟨t,ht,a,ha⟩ := cone_le_iSup_iff.mp cov r le_rfl
    exact ⟨t,ht,by cases a; exact Or.inr ha; exact Or.inl ha⟩
  choose g le dec using step
  obtain ⟨q,qp,level⟩ := fusion p g le
  refine ⟨q,qp,fun u n h => ?_⟩
  obtain ⟨r,cov⟩ := level n
  exact u.decide (v n) (fun i => g n (r i)) cov (fun i => dec _ _) h

end InfinitaryCombinatorics.Forcing.Sacks
