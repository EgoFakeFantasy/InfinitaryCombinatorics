import Formalizations.MeetingMADNegative.RichLift
import Formalizations.MeetingMADNegative.SelectiveSpacing

namespace Formalizations.MeetingMADNegative

open Filter

def markList (A : Finset ℕ) (l : List ℕ) : List Bool :=
  l.map (fun x => decide (x ∈ A))

theorem markList_length (A : Finset ℕ) (l : List ℕ) :
    (markList A l).length = l.length := by simp [markList]

theorem markList_count (A : Finset ℕ) {l : List ℕ} (hn : l.Nodup) :
    (markList A l).count true = (l.toFinset ∩ A).card := by
  induction l with
  | nil => simp [markList]
  | cons x xs ih =>
      have hh := List.nodup_cons.mp hn
      by_cases hx : x ∈ A
      · have he : (insert x xs.toFinset) ∩ A = insert x (xs.toFinset ∩ A) := Finset.insert_inter_of_mem hx
        have hn' : x ∉ xs.toFinset ∩ A := by
          simp [hh.1]
        rw [List.toFinset_cons]
        change (decide (x ∈ A) :: markList A xs).count true = ((insert x xs.toFinset) ∩ A).card
        simp [hx,he,Finset.card_insert_of_notMem hn',ih hh.2]
      · have he : (insert x xs.toFinset) ∩ A = xs.toFinset ∩ A := by
          ext y
          by_cases hy : y=x
          · subst y
            simp [hx]
          · simp [hy]
        rw [List.toFinset_cons]
        change (decide (x ∈ A) :: markList A xs).count true = ((insert x xs.toFinset) ∩ A).card
        simp [hx,he,ih hh.2]

theorem markList_hit {A : Finset ℕ} {l : List ℕ} {x : ℕ}
    (hx : x ∈ l) (hxA : x ∈ A) :
    ∃ i : ℕ, (markList A l)[i]? = some true ∧ l[i]? = some x := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hx
  have hx' : l[i]? = some x := (List.getElem?_eq_getElem hi).trans (congrArg some he)
  exact ⟨i,by simp [markList,List.getElem?_map,hx',hxA],hx'⟩

/-- The old literal free base has exactly r nonbase packet positions. -/
theorem RichLift.extras_card {Y F : Set ℕ} {k r : ℕ}
    (L : RichLift Y F k r) (p : RawBase Y (k-r)) :
    ((L.packet p) \ p.points.toFinset).card = r := by
  rw [Finset.card_sdiff_of_subset (L.base_subset p),L.card_eq p,p.card]
  have := L.proper
  omega

/-- Each decided finite menu yields an actual position mask on its raw base,
with at most h selected coordinates and a nonempty remaining free base. -/
theorem rich_high_position_mask {Y F : Set ℕ} {k r : ℕ}
    (L : RichLift Y F k r) (p : RawBase Y (k-r))
    (M : Finset (Finset ℕ)) (h : ℕ) (hM : M.card ≤ h)
    (hsub : ∀ B ∈ M, B ⊆ L.packet p) :
    ∃ mask : List Bool, mask.length = k-r ∧ mask.count true ≤ h ∧
      r+mask.count true < k ∧
      ∀ B ∈ M, r+h < B.card → ∃ (i x : ℕ),
        mask[i]? = some true ∧ p.points[i]? = some x ∧ x ∈ B := by
  classical
  let Hi := M.filter (fun B => r+h < B.card)
  have hHi : Hi.card ≤ h := (Finset.card_filter_le _ _).trans hM
  have hHm : ∀ B ∈ Hi, B ⊆ L.packet p ∧ Hi.card+r ≤ B.card := by
    intro B hB
    have hh := Finset.mem_filter.mp hB
    exact ⟨hsub B hh.1,by omega⟩
  obtain ⟨A,hA,hcard,hmeet⟩ := anchor_high_menu_set
    (L.packet p) p.points.toFinset Hi r (L.base_subset p)
    (L.extras_card p).le hHm
  let mask := markList A p.points
  have hmask : mask.count true = Hi.card := by
    rw [show mask = markList A p.points from rfl, markList_count A p.nodup]
    have hh : p.points.toFinset ∩ A = A := Finset.inter_eq_right.mpr hA
    rw [hh,hcard]
  have hrk : r+mask.count true < k := by
    rw [hmask]
    by_cases hn : Hi.Nonempty
    · obtain ⟨B,hB⟩ := hn
      have hlarge := (Finset.mem_filter.mp hB).2
      have hle : B.card ≤ k := (Finset.card_le_card (hHm B hB).1).trans_eq (L.card_eq p)
      omega
    · have hzero : Hi.card = 0 := by
        exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
      rw [hzero,add_zero]
      exact L.proper
  refine ⟨mask, (markList_length A _).trans p.length_eq,
    hmask.symm ▸ hHi, hrk,?_⟩
  intro B hB hhigh
  obtain ⟨x,hx⟩ := hmeet B (Finset.mem_filter.mpr ⟨hB,hhigh⟩)
  have hxA := (Finset.mem_inter.mp hx).1
  have hxB := (Finset.mem_inter.mp hx).2
  obtain ⟨i,hi,hxi⟩ := markList_hit (List.mem_toFinset.mp (hA hxA)) hxA
  exact ⟨i,x,hi,hxi,hxB⟩

/-- Restriction changes only the allowed free carrier, never the literal
packet associated with a base. -/
def RawBase.widen {Y Z : Set ℕ} {b : ℕ} (h : Z ⊆ Y)
    (p : RawBase Z b) : RawBase Y b :=
  ⟨p.points,p.sorted,p.length_eq,fun x hx => h (p.mem x hx)⟩

def RichLift.restrict {Y Z F : Set ℕ} {k r : ℕ}
    (L : RichLift Y F k r) (h : Z ⊆ Y) : RichLift Z F k r where
  disjoint := L.disjoint.mono_left h
  proper := L.proper
  packet p := L.packet (p.widen h)
  card_eq p := L.card_eq (p.widen h)
  base_subset p := L.base_subset (p.widen h)
  extras_mem p := L.extras_mem (p.widen h)

/-- Finite mask type, literally lists of Boolean positions of fixed arity. -/
abbrev FixedMask (k : ℕ) := {l : List Bool // l.length = k}

noncomputable instance (k : ℕ) : Finite (FixedMask k) := by
  let f : FixedMask k → (Fin k → Bool) :=
    fun l i => l.val[i.val]'(by rw [l.property]; exact i.isLt)
  apply Finite.of_injective f
  intro l l' he
  apply Subtype.ext
  apply List.ext_getElem
  · exact l.property.trans l'.property.symm
  · intro i hi hi'
    have hik : i < k := by simpa [l.property] using hi
    exact congrFun he ⟨i,hik⟩

/-- Same original anchor budget and one common positional mask on a
selective carrier. The menu is arbitrary; no uniformity of its values was
assumed. -/
theorem rich_homogeneous_pattern (U : Ultrafilter ℕ)
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {Y F : Set ℕ} {k r : ℕ} (hy : Y ∈ U) (L : RichLift Y F k r)
    (menu : Finset ℕ → Finset (Finset ℕ)) (h : ℕ)
    (hM : ∀ p, (menu (L.packet p)).card ≤ h)
    (hsub : ∀ p B, B ∈ menu (L.packet p) → B ⊆ L.packet p) :
    ∃ Z : Set ℕ, ∃ (hZ : Z ⊆ Y), Z ∈ U ∧
      ∃ mask : List Bool, mask.length = k-r ∧ mask.count true ≤ h ∧
        r+mask.count true < k ∧
        StableHighPattern (L.restrict hZ) menu h mask := by
  classical
  have hchoose : ∀ p : RawBase Y (k-r), ∃ mask : FixedMask (k-r),
      mask.val.count true ≤ h ∧ r+mask.val.count true < k ∧
      ∀ B ∈ menu (L.packet p), r+h < B.card → ∃ (i x : ℕ),
        mask.val[i]? = some true ∧ p.points[i]? = some x ∧ x ∈ B := by
    intro p
    obtain ⟨mask,hlen,hc,hproper,hp⟩ := rich_high_position_mask L p
      (menu (L.packet p)) h (hM p) (hsub p)
    exact ⟨⟨mask,hlen⟩,hc,hproper,hp⟩
  choose mask hm hproper hp using hchoose
  let color : List ℕ → FixedMask (k-r) := fun l =>
    if hl : l.Pairwise (· < ·) ∧ l.length = k-r ∧ ∀ x ∈ l, x ∈ Y
    then mask ⟨l,hl.1,hl.2.1,hl.2.2⟩
    else ⟨List.replicate (k-r) false,by simp⟩
  obtain ⟨H,hH,v,hhom⟩ := selective_list_ramsey U hu hs (k-r) color
  let Z := H ∩ Y
  have hZ : Z ⊆ Y := Set.inter_subset_right
  have hz : Z ∈ U := inter_mem hH hy
  have hcol : ∀ p : RawBase Z (k-r), mask (p.widen hZ) = v := by
    intro p
    have hl : p.points.Pairwise (· < ·) ∧ p.points.length = k-r ∧
        ∀ x ∈ p.points, x ∈ Y :=
      ⟨p.sorted,p.length_eq,fun x hx => (p.mem x hx).2⟩
    have htemp : color p.points = mask (p.widen hZ) := by
      unfold color
      rw [dite_eq_left hl]
      rfl
    exact htemp.symm.trans (hhom p.points p.sorted p.length_eq
      (fun x hx => (p.mem x hx).1))
  have hZun : UnboundedCarrier Z := carrier_tail_nonempty U hu hz
  obtain ⟨l,hls,hll,hlmem⟩ := gapRoom_unbounded hZun (k-r) 0
  let p0 : RawBase Z (k-r) :=
    ⟨l,hls,hll,fun x hx => (hlmem x hx).1⟩
  have hc := hm (p0.widen hZ)
  have hpr := hproper (p0.widen hZ)
  rw [hcol p0] at hc hpr
  refine ⟨Z,hZ,hz,v.val,v.property,hc,hpr,?_⟩
  intro p B hB hhigh
  have hhit := hp (p.widen hZ) B hB hhigh
  rw [hcol p] at hhit
  exact hhit

#print axioms rich_high_position_mask
#print axioms rich_homogeneous_pattern

end Formalizations.MeetingMADNegative


