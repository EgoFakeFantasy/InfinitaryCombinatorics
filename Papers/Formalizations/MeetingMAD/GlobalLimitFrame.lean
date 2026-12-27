import Formalizations.MeetingMAD.GlobalCalendarRecursion
import InfinitaryCombinatorics.Invariants.Cofinality

/-!
# The limit-cardinal calendar frame
Completed relative-prefix tables are reused at proper limit roots.
-/
namespace Formalizations.MeetingMAD

open Set Cardinal Ordinal
open InfinitaryCombinatorics Invariants MADTheory MADTheory.ShelahPlate

/-- Downward closed previously completed chunks suffice at an arbitrary
limit root: an uncountable-cofinality root is a covered chunk, and a
countable-cofinality root is a countable union of actual completed chunks. -/
theorem ReaderChunk.chunkable_downward_cover {K L : Type}
    {C : K → ReaderChunk} {A : Set GIndex} (D : L → Set GIndex)
    (inside : ∀ l, D l ⊆ A) (done : ∀ l, ReaderChunk.Covered C (D l))
    (down : ∀ l x y, y ∈ D l → x ∈ A → x ≤ y → x ∈ D l)
    (cov : ∀ x ∈ A, ∃ l, x ∈ D l) :
    ReaderChunk.Chunkable C A := by
  classical
  by_cases empty : A = ∅
  · subst A
    apply ReaderChunk.chunkable_small
    simpa using (lt_min (aleph0_pos.trans aleph0_lt_boundingNumber) (aleph0_pos.trans aleph0_lt_splittingNumber) : (0 : Cardinal) < min boundingNumber R0.splittingNumber)
  by_cases cf : ℵ₀ < Order.cof A
  · apply ReaderChunk.chunkable_covered
    intro Y hY hsub
    let Z : Set A := Subtype.val ⁻¹' Y
    have hZ : Z.Countable := hY.preimage Subtype.val_injective
    have ncf : ¬ IsCofinal Z :=
      fun h => cf.not_ge ((Order.cof_le h).trans (le_aleph0_iff_set_countable.mpr hZ))
    obtain ⟨a,ha⟩ := not_isCofinal_iff.mp ncf
    obtain ⟨l,hl⟩ := cov a.val a.property
    have ysub : Y ⊆ D l := fun x hx =>
      down l x a.val hl (hsub hx) (ha ⟨x,hsub hx⟩ hx).le
    obtain ⟨k,hk,ki⟩ := done l Y hY ysub
    exact ⟨k,hk,ki.trans (inside l)⟩
  · obtain ⟨L,hL,hcard⟩ := Order.exists_cof_eq A
    have non : A.Nonempty := Set.nonempty_iff_ne_empty.mpr empty
    obtain ⟨x,hx⟩ := non
    obtain ⟨y,hy,_⟩ := hL ⟨x,hx⟩
    have hn : L.Nonempty := ⟨y,hy⟩
    have ct : L.Countable := le_aleph0_iff_set_countable.mp
      (hcard.trans_le (le_of_not_gt cf))
    obtain ⟨f,hf⟩ := ct.exists_eq_range hn
    choose l hl using fun n => cov (f n).val (f n).property
    refine ⟨fun n => D (l n),fun n => inside _,?_,fun n => Or.inl (done _)⟩
    intro x hx
    obtain ⟨a,ha,hxa⟩ := hL ⟨x,hx⟩
    rw [hf] at ha
    obtain ⟨n,rfl⟩ := ha
    exact ⟨n,down _ x (f n).val (hl n) hx hxa⟩

/-- Convert the cardinal initial-order hypothesis to an actual order
type identity, not merely a bijection of cardinalities. -/
theorem global_initialOrder_type {Y : Set GIndex} {κ : Cardinal}
    (h : InitialOrder Y κ) : typeLT Y = κ.ord := by
  apply le_antisymm
  · by_contra! bad
    obtain ⟨x,hx⟩ := Ordinal.typein_surj ((· < ·) : Y → Y → Prop) bad
    have w : #(Iio x) = κ := (congrArg Ordinal.card hx).trans (card_ord _)
    have z : #(Iio x) ≤ #((Y ∩ Iio x.val) : Set GIndex) :=
      mk_le_of_injective (f := fun y : Iio x =>
        (⟨y.val.val,y.val.property,y.property⟩ : ↑(Y ∩ Iio x.val : Set GIndex)))
        (fun _ _ e => Subtype.ext (Subtype.ext (congrArg
          (fun t : ↑(Y ∩ Iio x.val : Set GIndex) => t.val) e)))
    exact (h.2 _ x.property).not_ge (w.symm.le.trans z)
  · exact (ord_le_type (α := Y) LT.lt).trans' (h.1 ▸ le_rfl)

/-- Coherent actual root at each smaller cardinal. -/
noncomputable def actualCardinalRoot {Y : Set GIndex} {κ : Cardinal}
    (h : InitialOrder Y κ) (ρ : {ρ : Cardinal // ρ < κ}) : Y :=
  (Ordinal.typein_surj ((· < ·) : Y → Y → Prop)
    (by rw [global_initialOrder_type h]; exact ord_lt_ord.mpr ρ.property)).choose

theorem actualCardinalRoot_type {Y : Set GIndex} {κ : Cardinal}
    (h : InitialOrder Y κ) (ρ : {ρ : Cardinal // ρ < κ}) :
    Ordinal.typein ((· < ·) : Y → Y → Prop) (actualCardinalRoot h ρ) = ρ.val.ord :=
  (Ordinal.typein_surj ((· < ·) : Y → Y → Prop)
    (by rw [global_initialOrder_type h]; exact ord_lt_ord.mpr ρ.property)).choose_spec

/-- Prefix rank is the cardinal of the true physical initial segment. -/
theorem actualPrefix_card (Y : Set GIndex) (i : Y) :
    #((Y ∩ Iio i.val) : Set GIndex) =
      (Ordinal.typein ((· < ·) : Y → Y → Prop) i).card := by
  have eq : #((Y ∩ Iio i.val) : Set GIndex) = #(Iio i) := by
    apply Cardinal.eq.mpr
    exact ⟨⟨fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩,
      fun x => ⟨x.val.val,x.val.property,x.property⟩,fun _ => rfl,fun _ => rfl⟩⟩
  exact eq.trans rfl

theorem actualRoot_prefix_card {Y : Set GIndex} {κ : Cardinal}
    (h : InitialOrder Y κ) (ρ : {ρ : Cardinal // ρ < κ}) :
    #((Y ∩ Iio (actualCardinalRoot h ρ).val) : Set GIndex) = ρ.val := by
  rw [actualPrefix_card,actualCardinalRoot_type,card_ord]

/-- Rank on the physical order, retaining the actual coordinates. -/
def physicalRank (Y : Set GIndex) (x : GIndex) : Cardinal :=
  #((Y ∩ Iio x) : Set GIndex)

theorem physicalRank_mono (Y : Set GIndex) : Monotone (physicalRank Y) :=
  fun _ _ h => mk_le_mk_of_subset (inter_subset_inter_right _ (Iio_subset_Iio h))

def rankPrefix (Y : Set GIndex) (ρ : Cardinal) : Set GIndex :=
  {x ∈ Y | physicalRank Y x < ρ}

theorem rankPrefix_mono (Y : Set GIndex) {a b : Cardinal} (h : a ≤ b) :
    rankPrefix Y a ⊆ rankPrefix Y b := fun _ x => ⟨x.1,x.2.trans_le h⟩

theorem rankPrefix_eq_root {Y : Set GIndex} {κ : Cardinal}
    (h : InitialOrder Y κ) (ρ : {ρ : Cardinal // ρ < κ}) :
    rankPrefix Y ρ.val = Y ∩ Iio (actualCardinalRoot h ρ).val := by
  ext x
  constructor
  · rintro ⟨hx,hr⟩
    refine ⟨hx,?_⟩
    have e : (Ordinal.typein ((· < ·) : Y → Y → Prop) (⟨x,hx⟩ : Y)).card < ρ.val := by
      rw [←actualPrefix_card]
      exact hr
    have t := lt_ord.mpr e
    rw [←actualCardinalRoot_type h ρ,Ordinal.typein_lt_typein] at t
    exact t
  · rintro ⟨hx,hr⟩
    refine ⟨hx,?_⟩
    change physicalRank Y x < ρ.val
    rw [physicalRank,actualPrefix_card Y (⟨x,hx⟩ : Y),←lt_ord,
      ←actualCardinalRoot_type h ρ,Ordinal.typein_lt_typein]
    exact hr

theorem rankPrefix_card {Y : Set GIndex} {κ ρ : Cardinal}
    (h : InitialOrder Y κ) (r : ρ < κ) :
    #(rankPrefix Y ρ) = ρ := by
  rw [rankPrefix_eq_root h ⟨ρ,r⟩]
  exact actualRoot_prefix_card h ⟨ρ,r⟩

theorem rankPrefix_initial {Y : Set GIndex} {κ ρ : Cardinal}
    (h : InitialOrder Y κ) (r : ρ < κ) :
    InitialOrder (rankPrefix Y ρ) ρ :=
  ⟨rankPrefix_card h r,fun x hx =>
    (mk_le_mk_of_subset (show rankPrefix Y ρ ∩ Iio x ⊆ Y ∩ Iio x
      from fun _ a => ⟨a.1.1,a.2⟩)).trans_lt hx.2⟩

abbrev LimitKey (κ : Cardinal) :=
  Option {ρ : Cardinal // boundingNumber ≤ ρ ∧ ρ < κ}

noncomputable def limitTop {κ : Cardinal} : LimitKey κ → Cardinal
  | none => boundingNumber
  | some r => Order.succ r.val

noncomputable def limitChild {κ : Cardinal} (Y : Set GIndex) : LimitKey κ → Set GIndex
  | none => rankPrefix Y boundingNumber
  | some r => rankPrefix Y (Order.succ r.val) \ rankPrefix Y r.val

noncomputable def limitCoords {κ : Cardinal} (Y : Set GIndex) (k : LimitKey κ) : Set GIndex :=
  rankPrefix Y (limitTop k)

theorem limitTop_ge_b {κ : Cardinal} (k : LimitKey κ) :
    boundingNumber ≤ limitTop k := by
  cases k with
  | none => exact le_rfl
  | some r => exact r.property.1.trans (Order.le_succ _)

theorem limitTop_lt {κ : Cardinal} (bκ : boundingNumber < κ)
    (lim : ∀ ρ < κ, Order.succ ρ < κ) (k : LimitKey κ) :
    limitTop k < κ := by
  cases k with
  | none => exact bκ
  | some r => exact lim _ r.property.2

theorem limitTop_regular {κ : Cardinal} (k : LimitKey κ) :
    (limitTop k).IsRegular := by
  cases k with
  | none => exact boundingNumber_regular
  | some r => exact isRegular_succ (aleph0_lt_boundingNumber.le.trans r.property.1)

theorem limitChild_subset {κ : Cardinal} (Y : Set GIndex) (k : LimitKey κ) :
    limitChild Y k ⊆ limitCoords Y k := by
  cases k with
  | none => exact Subset.rfl
  | some r => exact sdiff_subset

theorem limitChild_eq_rank {κ : Cardinal} {Y : Set GIndex}
    (r : {ρ : Cardinal // boundingNumber ≤ ρ ∧ ρ < κ}) (x : GIndex) :
    x ∈ limitChild Y (some r) ↔ x ∈ Y ∧ physicalRank Y x = r.val := by
  constructor
  · rintro ⟨⟨hx,hlt⟩,hn⟩
    exact ⟨hx,le_antisymm (Order.lt_succ_iff.mp hlt)
      (le_of_not_gt fun h => hn ⟨hx,h⟩)⟩
  · rintro ⟨hx,h⟩
    exact ⟨⟨hx,h.trans_lt (Order.lt_succ _)⟩,fun hm => h.not_lt hm.2⟩

theorem limitChild_convex {κ : Cardinal} {Y : Set GIndex}
    (conv : TimeConvex Y) (k : LimitKey κ) :
    TimeConvex (limitChild Y k) := by
  cases k with
  | none =>
    rintro a ⟨ha,ar⟩ b ⟨hb,br⟩ c ac cb
    exact ⟨conv a ha b hb c ac cb,(physicalRank_mono Y cb).trans_lt br⟩
  | some r =>
    intro a ha b hb c ac cb
    obtain ⟨hay,hr⟩ := (limitChild_eq_rank r a).mp ha
    obtain ⟨hby,hr'⟩ := (limitChild_eq_rank r b).mp hb
    exact (limitChild_eq_rank r c).mpr ⟨conv a hay b hby c ac cb,le_antisymm
      ((physicalRank_mono Y cb).trans_eq hr') (hr.symm.le.trans (physicalRank_mono Y ac))⟩

theorem limitChild_card {κ : Cardinal} {Y : Set GIndex}
    (h : InitialOrder Y κ) (bκ : boundingNumber < κ)
    (lim : ∀ ρ < κ, Order.succ ρ < κ) (k : LimitKey κ) :
    #(limitChild Y k) = limitTop k := by
  cases k with
  | none => exact rankPrefix_card h bκ
  | some r =>
    have ht := rankPrefix_card h (lim _ r.property.2)
    have hb := rankPrefix_card h r.property.2
    refine le_antisymm ((mk_le_mk_of_subset (limitChild_subset Y (some r))).trans_eq ht) ?_
    by_contra! bad
    have cover : rankPrefix Y (Order.succ r.val) ⊆
        rankPrefix Y r.val ∪ limitChild Y (some r) := by
      intro x hx
      by_cases e : x ∈ rankPrefix Y r.val
      · exact Or.inl e
      · exact Or.inr ⟨hx,e⟩
    have hc := ((mk_le_mk_of_subset cover).trans (mk_union_le _ _)).trans_lt
      (add_lt_of_lt (aleph0_lt_boundingNumber.le.trans (limitTop_ge_b (some r)))
        (hb.trans_lt (Order.lt_succ _)) bad)
    exact hc.ne ht

theorem limitChild_initial {κ : Cardinal} {Y : Set GIndex}
    (h : InitialOrder Y κ) (bκ : boundingNumber < κ)
    (lim : ∀ ρ < κ, Order.succ ρ < κ) (k : LimitKey κ) :
    InitialOrder (limitChild Y k) (limitTop k) := by
  refine ⟨limitChild_card h bκ lim k,fun x hx => ?_⟩
  have h' := limitChild_subset Y k hx
  exact (mk_le_mk_of_subset (show limitChild Y k ∩ Iio x ⊆ Y ∩ Iio x
    from fun _ z => ⟨(limitChild_subset Y k z.1).1,z.2⟩)).trans_lt h'.2

theorem limitChild_disjoint {κ : Cardinal} (Y : Set GIndex)
    (k l : LimitKey κ) (ne : k ≠ l) :
    Disjoint (limitChild Y k) (limitChild Y l) := by
  apply Set.disjoint_left.mpr
  cases k with
  | none =>
    cases l with
    | none => exact (ne rfl).elim
    | some r =>
      intro x hx hy
      have h := (limitChild_eq_rank r x).mp hy
      exact hx.2.not_ge (r.property.1.trans_eq h.2.symm)
  | some r =>
    cases l with
    | none =>
      intro x hx hy
      have h := (limitChild_eq_rank r x).mp hx
      exact hy.2.not_ge (r.property.1.trans_eq h.2.symm)
    | some s =>
      intro x hx hy
      have a := (limitChild_eq_rank r x).mp hx
      have b := (limitChild_eq_rank s x).mp hy
      exact ne (congrArg some (Subtype.ext (a.2.symm.trans b.2)))

theorem limitChild_cover {κ : Cardinal} {Y : Set GIndex}
    (h : InitialOrder Y κ) {x : GIndex} (hx : x ∈ Y) :
    ∃ k : LimitKey κ, x ∈ limitChild Y k := by
  by_cases e : physicalRank Y x < boundingNumber
  · exact ⟨none,⟨hx,e⟩⟩
  · let r : {ρ : Cardinal // boundingNumber ≤ ρ ∧ ρ < κ} :=
      ⟨physicalRank Y x,le_of_not_gt e,h.2 x hx⟩
    exact ⟨some r,(limitChild_eq_rank r x).mpr ⟨hx,rfl⟩⟩

/-- Cardinal cofinality inputs, with no ordinal placement or ideal
hypotheses included. Dodd--Jensen supplies these on regular cardinals. -/
structure LocalReaderRows (Y : Set GIndex) (κ : Cardinal) where
  T : Type
  read : T → ℕ → GIndex
  inside : ∀ t, range (read t) ⊆ Y
  card : #T ≤ κ
  cover : ∀ Z : Set GIndex, Z.Countable → Z ⊆ Y → ∃ t, Z ⊆ range (read t)

def ReaderSupplyOnRegular : Prop :=
  ∀ (Y : Set GIndex) (κ : Cardinal), #Y = κ → ℵ₀ < κ → κ.IsRegular →
    Nonempty (LocalReaderRows Y κ)

theorem initial_iic_small {Y : Set GIndex} {κ : Cardinal} (h : InitialOrder Y κ)
    (inf : ℵ₀ ≤ κ) {x : GIndex} (hx : x ∈ Y) :
    #((Y ∩ Iic x) : Set GIndex) < κ := by
  have sub : Y ∩ Iic x ⊆ insert x (Y ∩ Iio x) := by
    rintro y ⟨hy,hxy⟩
    have hxy' : y ≤ x := hxy
    rcases hxy'.eq_or_lt with e | e
    · exact Or.inl e
    · exact Or.inr ⟨hy,e⟩
  exact ((mk_le_mk_of_subset sub).trans mk_insert_le).trans_lt
    (add_one_lt_of_lt inf (h.2 _ hx))

theorem ReaderChunk.regular_section {Y A : Set GIndex} {κ : Cardinal}
    (ord : InitialOrder Y κ) (card : #A = κ) (inside : A ⊆ Y)
    (bκ : boundingNumber ≤ κ) (reg : κ.IsRegular)
    (rows : LocalReaderRows Y κ) :
    ∃ C : ReaderChunk, C.coords = Y ∧ C.slots = A := by
  classical
  have inf : ℵ₀ < κ := aleph0_lt_boundingNumber.trans_le bκ
  have cf : ℵ₀ < Order.cof Y := by
    rw [←Ordinal.cof_type,global_initialOrder_type ord,reg.cof_ord]
    exact inf
  have bnd (t : rows.T) : ∃ a : Y, ∀ n, rows.read t n ≤ a.val := by
    let Z : Set Y := Subtype.val ⁻¹' range (rows.read t)
    have hZ : Z.Countable := (countable_range _).preimage Subtype.val_injective
    have no : ¬ IsCofinal Z := fun h =>
      cf.not_ge ((Order.cof_le h).trans (le_aleph0_iff_set_countable.mpr hZ))
    obtain ⟨a,ha⟩ := not_isCofinal_iff.mp no
    exact ⟨a,fun n => (ha ⟨rows.read t n,rows.inside t (mem_range_self n)⟩
      (mem_range_self n)).le⟩
  choose a ha using bnd
  refine ⟨⟨Y,A,inside,rows.T,rows.read,rows.inside,rows.cover,fun t => (a t).val,ha,?_ ,
    rows.card.trans_eq card.symm,?_⟩,rfl,rfl⟩
  · rwa [card]
  · intro t
    rw [card]
    exact (mk_le_mk_of_subset (inter_subset_inter_left _ inside)).trans_lt
      (initial_iic_small ord inf.le (a t).property)

/-- All top charts in the limit-cardinal frame are actual full relative
prefixes through a regular-cardinal slice. -/
theorem exists_limit_chunks {Y : Set GIndex} {κ : Cardinal}
    (R : RoleChannels) (d : ℕ) (conv : TimeConvex Y)
    (ord : InitialOrder Y κ) (bκ : boundingNumber < κ)
    (lim : ∀ ρ < κ, Order.succ ρ < κ)
    (supply : ReaderSupplyOnRegular) :
    ∃ C : LimitKey κ → ReaderChunk,
      (∀ k, (C k).coords = limitCoords Y k) ∧
      (∀ k, (C k).slots = limitChild Y k ∩ R.channel (readerRole d 0)) := by
  classical
  have each (k : LimitKey κ) :
      ∃ C : ReaderChunk, C.coords = limitCoords Y k ∧
        C.slots = limitChild Y k ∩ R.channel (readerRole d 0) := by
    have initial : InitialOrder (limitCoords Y k) (limitTop k) :=
      rankPrefix_initial ord (limitTop_lt bκ lim k)
    have slotCard : #((limitChild Y k ∩ R.channel (readerRole d 0)) : Set GIndex) =
        limitTop k := R.localized _ (limitChild_convex conv k)
          (limitChild_initial ord bκ lim k) (limitTop_ge_b k)
    obtain ⟨rows⟩ := supply (limitCoords Y k) (limitTop k) initial.1
      (aleph0_lt_boundingNumber.trans_le (limitTop_ge_b k)) (limitTop_regular k)
    exact ReaderChunk.regular_section initial slotCard
      (inter_subset_left.trans (limitChild_subset Y k))
      (limitTop_ge_b k) (limitTop_regular k) rows
  choose C h1 h2 using each
  exact ⟨C,h1,h2⟩

theorem limit_rankPrefix_chunkable {Y : Set GIndex} {κ : Cardinal}
    {K : Type} (tab : K ≃ LimitKey κ) {C : K → ReaderChunk}
    (hc : ∀ k, (C k).coords = limitCoords Y (tab k))
    (r : {ρ : Cardinal // boundingNumber ≤ ρ ∧ ρ < κ}) :
    ReaderChunk.Chunkable C (rankPrefix Y r.val) := by
  let L := {k : K // limitTop (tab k) ≤ r.val}
  let D (l : L) := limitCoords Y (tab l.val)
  have inside (l : L) : D l ⊆ rankPrefix Y r.val :=
    rankPrefix_mono Y l.property
  have done (l : L) : ReaderChunk.Covered C (D l) := by
    change ReaderChunk.Covered C (limitCoords Y (tab l.val))
    rw [←hc]
    exact ReaderChunk.covered_self C l.val
  have down (l : L) (x y : GIndex) (hy : y ∈ D l)
      (hx : x ∈ rankPrefix Y r.val) (le : x ≤ y) : x ∈ D l :=
    ⟨hx.1,(physicalRank_mono Y le).trans_lt hy.2⟩
  have cov (x : GIndex) (hx : x ∈ rankPrefix Y r.val) : ∃ l : L, x ∈ D l := by
    by_cases lo : physicalRank Y x < boundingNumber
    · refine ⟨⟨tab.symm none,by simpa only [tab.apply_symm_apply,limitTop] using r.property.1⟩,?_⟩
      change x ∈ limitCoords Y (tab (tab.symm none))
      rw [tab.apply_symm_apply]
      exact ⟨hx.1,lo⟩
    · let k : {ρ : Cardinal // boundingNumber ≤ ρ ∧ ρ < κ} :=
        ⟨physicalRank Y x,le_of_not_gt lo,hx.2.trans r.property.2⟩
      have top : limitTop (some k) ≤ r.val := Order.succ_le_of_lt hx.2
      refine ⟨⟨tab.symm (some k),by rwa [tab.apply_symm_apply]⟩,?_⟩
      change x ∈ limitCoords Y (tab (tab.symm (some k)))
      rw [tab.apply_symm_apply]
      exact ⟨hx.1,Order.lt_succ _⟩
  exact ReaderChunk.chunkable_downward_cover D inside done down cov

theorem limit_before_child {Y : Set GIndex} {κ : Cardinal}
    {K : Type} (tab : K ≃ LimitKey κ) {C : K → ReaderChunk}
    (hc : ∀ k, (C k).coords = limitCoords Y (tab k))
    (k : LimitKey κ) (i : GIndex) (hi : i ∈ limitChild Y k) :
    ReaderChunk.Chunkable C ((Y ∩ Iio i) \ limitChild Y k) := by
  cases k with
  | none =>
    have eq : ((Y ∩ Iio i) \ limitChild Y (none : LimitKey κ)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨⟨hx,hxi⟩,hnot⟩
      exact hnot ⟨hx,(physicalRank_mono Y hxi.le).trans_lt hi.2⟩
    rw [eq]
    apply ReaderChunk.chunkable_small
    simpa using (lt_min (aleph0_pos.trans aleph0_lt_boundingNumber)
      (aleph0_pos.trans aleph0_lt_splittingNumber) :
      (0 : Cardinal) < min boundingNumber R0.splittingNumber)
  | some r =>
    have ir := (limitChild_eq_rank r i).mp hi
    have eq : ((Y ∩ Iio i) \ limitChild Y (some r)) = rankPrefix Y r.val := by
      ext x
      constructor
      · rintro ⟨⟨hx,hxlt⟩,hout⟩
        have le := (physicalRank_mono Y hxlt.le).trans_eq ir.2
        exact ⟨hx,lt_of_le_of_ne le (fun eq =>
          hout ((limitChild_eq_rank r x).mpr ⟨hx,eq⟩))⟩
      · rintro ⟨hx,hlt⟩
        refine ⟨⟨hx,lt_of_not_ge fun e => hlt.not_ge
          (ir.2.symm.le.trans (physicalRank_mono Y e))⟩,?_⟩
        intro he
        exact hlt.ne ((limitChild_eq_rank r x).mp he).2
    rw [eq]
    exact limit_rankPrefix_chunkable tab hc r

/-- The complete local frame for a limit cardinal. The full initial b
slice and each later successor-size slice have their own RESERVED subset
of the common parent role; they are not read jobs allocated after the
target prefix closes. -/
theorem reader_limit_frame {Y : Set GIndex} {κ : Cardinal}
    (R : RoleChannels) (d : ℕ) (conv : TimeConvex Y)
    (ord : InitialOrder Y κ) (bκ : boundingNumber < κ)
    (lim : ∀ ρ < κ, Order.succ ρ < κ)
    (supply : ReaderSupplyOnRegular) :
    Nonempty (ReaderLocalFrame R Y κ d) := by
  classical
  let enc : LimitKey κ → Unit ⊕ GIndex
    | none => .inl ()
    | some k => .inr (actualCardinalRoot ord ⟨k.val,k.property.2⟩).val
  have encInj : Function.Injective enc := by
    intro k l eq
    rcases k with _ | k <;> rcases l with _ | l
    · rfl
    · cases eq
    · cases eq
    · have h : (actualCardinalRoot ord ⟨k.val,k.property.2⟩).val =
          (actualCardinalRoot ord ⟨l.val,l.property.2⟩).val := Sum.inr.inj eq
      have hh := congrArg (physicalRank Y) h
      have a := actualRoot_prefix_card ord ⟨k.val,k.property.2⟩
      have b := actualRoot_prefix_card ord ⟨l.val,l.property.2⟩
      change physicalRank Y (actualCardinalRoot ord ⟨k.val,k.property.2⟩).val = k.val at a
      change physicalRank Y (actualCardinalRoot ord ⟨l.val,l.property.2⟩).val = l.val at b
      exact congrArg some (Subtype.ext (a.symm.trans (hh.trans b)))
  letI : Small.{0} (LimitKey κ) := small_of_injective encInj
  let K : Type := Shrink (LimitKey κ)
  let tab : K ≃ LimitKey κ := (equivShrink _).symm
  obtain ⟨D,hcoords,hslots⟩ := exists_limit_chunks R d conv ord bκ lim supply
  let C (k : K) := D (tab k)
  let child (k : K) := limitChild Y (tab k)
  have hc (k : K) : (C k).coords = limitCoords Y (tab k) := hcoords _
  have hs (k : K) : (C k).slots = child k ∩ R.channel (readerRole d 0) := hslots _
  refine ⟨⟨K,C,?_,fun _ => 0,?_,?_,K,child,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro k
    rw [hc]
    exact fun _ h => h.1
  · intro k
    rw [hs]
    exact inter_subset_right
  · intro k l ne
    rw [hs,hs]
    exact (limitChild_disjoint Y (tab k) (tab l) (fun e => ne (tab.injective e))).mono
      inter_subset_left inter_subset_left
  · intro k
    exact (limitChild_subset Y (tab k)).trans fun _ h => h.1
  · intro k
    change #(limitChild Y (tab k)) < κ
    rw [limitChild_card ord bκ lim]
    exact limitTop_lt bκ lim (tab k)
  · intro k
    change InitialOrder (limitChild Y (tab k)) (#(limitChild Y (tab k)))
    rw [limitChild_card ord bκ lim]
    exact limitChild_initial ord bκ lim (tab k)
  · intro k
    exact limitChild_convex conv (tab k)
  · intro k l ne
    exact limitChild_disjoint Y (tab k) (tab l) (fun e => ne (tab.injective e))
  · intro x hx
    obtain ⟨k,hk⟩ := limitChild_cover ord hx
    refine ⟨tab.symm k,?_⟩
    change x ∈ limitChild Y (tab (tab.symm k))
    rwa [tab.apply_symm_apply]
  · intro k i hi
    exact limit_before_child tab hc (tab k) i hi

end Formalizations.MeetingMAD