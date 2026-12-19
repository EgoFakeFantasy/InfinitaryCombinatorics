import InfinitaryCombinatorics.Constructible.MorassLabelFamily

/-! # Initial factors of ordinal charts in L

At a common value, the full closed initial segment of the earlier
chart factors uniquely through the later one. Its last input need
not be the last input of either chart. The entire comparison graph
is represented in L, including when the domains differ.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square

universe u
namespace Universe
variable {α θ δ ε : Ordinal.{u}} {R : L.{u}.Domain}

def InitialGraph {x : δ.ToType} (k : Set.Iic x ↪o ε.ToType) (K : L.{u}.Domain) : Prop :=
  ∀ a b, Rd_entry_d a b K ↔
    ∃ z : Set.Iic x, a = inner.point z.val ∧ b = inner.point (k z)

def InitialFactors (α θ : Ordinal.{u}) (R : L.{u}.Domain) : Prop :=
  ∀ (i j : α.ToType), i ≤ j → ∀ F H, Rd_entry_d (inner.point i) F R →
    Rd_entry_d (inner.point j) H R →
    ∀ {δ ε : Ordinal.{u}} (f : δ.ToType ↪o θ.ToType) (g : ε.ToType ↪o θ.ToType),
      inner.Represents F f → inner.Represents H g →
      ∀ x y, f x = g y → ∃! k : Set.Iic x ↪o ε.ToType,
        (∀ z, g (k z) = f z.val) ∧ ∃ K, InitialGraph k K

private theorem point_subset {i j : α.ToType} :
    L.MemberSubset (inner.point i) (inner.point j) ↔ i ≤ j := by
  constructor
  · intro h
    exact le_of_not_gt fun l => KP.mem_irrefl_d (ZF.modelsKP innerZF) _
      (h _ (inner.point_lt.mpr l))
  intro h
  rcases h.eq_or_lt with rfl|l
  · exact fun _ a => a
  exact inner.transitive _ _ (inner.point_lt.mpr l)

private theorem read_initial {F H K s : L.{u}.Domain}
    {f : δ.ToType ↪o θ.ToType} {g : ε.ToType ↪o θ.ToType}
    (p : inner.Represents F f) (q : inner.Represents H g) (x : δ.ToType)
    (cut : L.SuccessorOf s (inner.point x))
    (a : Arrow_d s (inner.val ε) K) (c : Product_d K H F) :
    ∃! k : Set.Iic x ↪o ε.ToType, (∀ z, g (k z) = f z.val) ∧ ∃ B, InitialGraph k B := by
  have mem (z : Set.Iic x) : L.mem (inner.point z.val) s := by
    rcases (show z.val ≤ x from z.property).eq_or_lt with e|l
    · rw [e]
      exact cut.predecessor_mem
    exact (cut _).mpr (.inl (inner.point_lt.mpr l))
  have get (z : Set.Iic x) : ∃ w : ε.ToType, Rd_entry_d (inner.point z.val) (inner.point w) K := by
    obtain ⟨w,m,e⟩ := a.fn.2.1 _ (mem z)
    obtain ⟨w,rfl⟩ := inner.points m
    exact ⟨w,e⟩
  choose k r using get
  have mono : StrictMono k := fun i j l =>
    inner.point_lt.mp ((a.strict (r i) (r j)).mp (inner.point_lt.mpr l))
  have eq (z : Set.Iic x) : g (k z) = f z.val :=
    inner.point_inj (p.arrow.eq (c _ _ _ (r z) (q.2 _)) (p.2 _))
  refine ⟨OrderEmbedding.ofStrictMono k mono,⟨eq,K,?_⟩,?_⟩
  · intro b d
    constructor
    · intro e
      have pos : ∃ z : Set.Iic x, b = inner.point z.val := by
        rcases pred_cases innerZF cut (a.fn.bound_l e).1 with l|l
        · exact ⟨⟨x,Set.mem_Iic.mpr le_rfl⟩,l⟩
        obtain ⟨z,zx,h⟩ := inner.below l
        exact ⟨⟨z,zx.le⟩,h⟩
      obtain ⟨z,rfl⟩ := pos
      exact ⟨z,rfl,a.eq e (r z)⟩
    rintro ⟨z,rfl,rfl⟩
    exact r z
  rintro l ⟨e,_⟩
  exact DFunLike.ext _ _ fun z => g.injective ((e z).trans (eq z).symm)

theorem LabelFamily.initial_iff (r : LabelFamily α θ R) :
    InitialFactors α θ R ↔ InitialMaps_d (inner.val α) (inner.val θ) R := by
  constructor
  · intro rows i j F H x y t s v ij m n e d cut vk dst
    obtain ⟨i,rfl⟩ := inner.points (r.2.2 _ _ m).1
    obtain ⟨j,rfl⟩ := inner.points (r.2.2 _ _ n).1
    obtain ⟨_,_,f,p,_⟩ := r.read m
    obtain ⟨ε,_,rfl⟩ := (inner.members _ _).mp vk
    obtain ⟨g,q⟩ := Ordinals.represents_iff.mpr dst
    obtain ⟨x,rfl,rfl⟩ := p.pair e
    obtain ⟨y,rfl,h⟩ := q.pair d
    obtain ⟨k,⟨eq,_⟩,_⟩ := rows i j (point_subset.mp ij) F H m n f g p q x y
      (inner.point_inj h)
    apply initial_factor innerZF p.arrow dst (inner.ordinal _) (inner.ordinal _) e d cut
    intro a z ax az
    obtain ⟨a,rfl,rfl⟩ := p.pair az
    let l : Set.Iic x := ⟨a,(inner.point_lt.mp ax).le⟩
    have v : Rd_entry_d (inner.point (k l)) (inner.point (f a)) H := by
      simpa only [eq l] using q.2 (k l)
    exact ⟨_,(dst.strict v d).mpr ((p.arrow.strict az e).mp ax),v⟩
  intro maps i j ij F H m n δ ε f g p q x y eq
  have e := p.2 x
  rw [eq] at e
  have vk : L.mem (inner.val ε) (inner.val α) := by
    obtain ⟨_,_,_,v,l,d,_⟩ := r.2.2 _ _ n
    have sub : L.MemberSubset (inner.val ε) v := by
      intro a m
      obtain ⟨_,u⟩ := q.arrow.get m
      exact (d.fn.bound_l u).1
    rcases lt_or_ge ε α with b|b
    · exact inner.into b
    exact (KP.mem_irrefl_d (ZF.modelsKP innerZF) v (sub _ (inner.le.mpr b _ l))).elim
  have cut := inner.successor (typein (α := δ.ToType) (· < ·) x)
  obtain ⟨_,a,c,_⟩ := maps _ _ _ _ _ _ _ _ _ (point_subset.mpr ij) m n e (q.2 y) cut vk q.arrow
  exact read_initial p q x cut a c

theorem initial_label_family (h : RegularInL α) (t : SuccessorInL α θ) :
    ∃ R, LabelFamily α θ R ∧ CommonPrefixes α θ R ∧
      BoundedDomains α θ R ∧ InitialFactors α θ R := by
  let f := fun _ : FreeVarId => inner.val α
  let ρ : Env L 0 := ⟨Fin.elim0,f⟩
  have rows := (factorCharts_sat_l (pairs innerZF) innerZF.1 ρ).mp
    ((Structure.satisfiesSentence_iff _ _).mp (factorCharts_models zfl) f)
  obtain ⟨R,r,a,c,_,b⟩ := rows _ _ _ inner.omega (inner.into h.1) h.2 ((successor_iff _ _).mpr t)
  exact ⟨R,r,(LabelFamily.prefix_iff r).mpr a,(LabelFamily.bounded_iff r).mpr b,
    (LabelFamily.initial_iff r).mpr c⟩

end Universe
end InfinitaryCombinatorics.Constructible
