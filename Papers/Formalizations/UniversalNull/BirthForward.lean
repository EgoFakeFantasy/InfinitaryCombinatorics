import Formalizations.UniversalNull.BirthReverse
import Formalizations.UniversalNull.TableInstallation

/-! A single Boolean state per table. Open demands include the entire
transported forest, not only a preselected finite list of tests. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.Birth
open Set MeasureTheory Filter SamplerState InfinitaryCombinatorics.Forcing KeyFiltration
open scoped InfinitaryCombinatorics.Forcing ENNReal

variable {Z ι : Type*} [TopologicalSpace Z]

abbrev OpenPos (Z : Type*) [TopologicalSpace Z] := {s : Set (World Z) // IsOpen s ∧ s.Nonempty}
abbrev Mounted (Z ι : Type*) [TopologicalSpace Z] := OpenPos Z × Rows Z ι

def old (u : OpenPart Z) := event (residual (World Z)) u.val u.property.measurableSet

def covers (w : World Z → (ι → Z) → World Z) (u : OpenPart Z) (p : Mounted Z ι) :=
  ∀ x ∈ p.1.val, ∀ z : ι → Z, (∀ i, z i ∈ (p.2.val i).val) → w x z ∈ u.val

def demand (w : World Z → (ι → Z) → World Z) (u : OpenPart Z) : Completion (Mounted Z ι) :=
  ⨆ p, ⨆ (_ : covers w u p), cone p

theorem cone_pair {P : Type*} [Preorder P] {p q : P} {x : Completion P}
    (h : ∀ r, r ≤ p → r ≤ q → cone r ≤ x) : cone p ⊓ cone q ≤ x := by
  rw [← disjoint_compl_right_iff,disjoint_iff]
  by_contra no
  obtain ⟨_,⟨r,rfl⟩,le⟩ := cone_dense.2 _ no
  have a : cone r ≤ cone p := le.trans (inf_le_left.trans inf_le_left)
  have b : cone r ≤ cone q := le.trans (inf_le_left.trans inf_le_right)
  obtain ⟨s,sr,sp⟩ := cone_compat.mp (show cone r ⊓ cone p ≠ ⊥ by
    rw [inf_eq_left.mpr a]; exact cone_pos _)
  obtain ⟨t,ts,tq⟩ := cone_compat.mp (show cone s ⊓ cone q ≠ ⊥ by
    rw [inf_eq_left.mpr ((cone_mono sr).trans b)]; exact cone_pos _)
  exact cone_pos t (bot_unique (disjoint_compl_right (h t (ts.trans sp) tq)
    ((cone_mono (ts.trans sr)).trans (le.trans inf_le_right))))

theorem covers_refine {w : World Z → (ι → Z) → World Z} {u : OpenPart Z}
    {p q : Mounted Z ι} (h : covers w u p) (le : q ≤ p) : covers w u q :=
  fun x hx z hz => h x (le.1 hx) z fun i => le.2 i (hz i)

variable [CompactSpace Z]

theorem install_state (w : World Z → (ι → Z) → World Z) :
    ∃ ρ : BoundedLatticeHom (events (residual (World Z))) (Completion (Mounted Z ι)),
      ∀ u p, covers w u p → cone p ≤ ρ (old u) := by
  obtain ⟨ρ,h⟩ := extend_demands old (demand w) ⟨⟨univ,isOpen_univ⟩,by
    apply top_unique
    apply (cone_span _).2
    rintro _ ⟨_,p,rfl⟩
    exact le_iSup₂_of_le p (fun _ _ _ _ => mem_univ _) le_rfl⟩ (by
      intro u e
      have empty : u.val = ∅ := by
        by_contra no
        have le : old u ≤ event _ _ MeasurableSet.empty := le_of_eq e
        obtain ⟨x,hx,k⟩ := (dense_of_mem_residual ((event_le _).mp le)).inter_open_nonempty _
          u.property (nonempty_iff_ne_empty.mpr no)
        exact k hx
      apply bot_unique
      apply iSup₂_le
      intro p hit
      obtain ⟨x,hx⟩ := p.1.property.2
      choose z hz using p.2.property
      exact (empty ▸ hit x hx z hz : w x z ∈ (∅ : Set (World Z))).elim) (by
      intro u v
      let s : OpenPart Z := ⟨u.val ∩ v.val,u.property.inter v.property⟩
      refine ⟨s,le_rfl,?_⟩
      simp only [demand,iSup_inf_eq,inf_iSup_eq]
      apply iSup₂_le
      intro p hp
      apply iSup₂_le
      intro q hq
      apply cone_pair
      intro r rp rq
      have a : covers w s r := fun x hx z hz =>
        ⟨covers_refine hq rp x hx z hz,covers_refine hp rq x hx z hz⟩
      exact le_iSup₂_of_le r a le_rfl)
  exact ⟨ρ,fun u p a => (le_iSup₂_of_le p a le_rfl).trans (h u)⟩

structure Installed (Z : Type*) [TopologicalSpace Z] (ν : Measure Input) (c : ι → Cell) where
  d : ℕ → Cell
  pieces : ∀ k, {i | (d i).2.1 = k}.Finite
  embedding : MeasurableEmbedding (rekey d)
  cover : support d = (support c)ᶜ
  null : ∀ K, MeasurableSet K → (ν (rekey d ⁻¹' K) = 0 ↔ ν ((support c)ᶜ ∩ K) = 0)
  w : World Z → (ι → Z) → World Z
  pin : ∀ x z i, ∀ y ∈ cyl (c i), (w x z).val y = z i
  rest : ∀ x z y, (w x z).val (rekey d y) = x.val y
  pin_read : ∀ x z i, ∀ y ∈ cyl (c i), ∀ t, seen (w x z) y t ↔ z i ∈ t.val
  rest_read : ∀ x z y t, seen (w x z) (rekey d y) t ↔ seen x y t
  state : BoundedLatticeHom (events (residual (World Z))) (Completion (Mounted Z ι))
  realize : ∀ u p, covers w u p → cone p ≤ state (old u)

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

include hb ha in
theorem installed [Fintype ι] (c : ι → Cell) (hc : Apart c) :
    Nonempty (Installed Z (law b a) c) := by
  obtain ⟨d,hd,fin,emb,rg,_,null⟩ := table_map b a hb ha c
  have eq := (rekey_range d).symm.trans rg
  choose w pin rest read stat using fun (x : World Z) z => install hc hd eq x z
  obtain ⟨ρ,hρ⟩ := install_state w
  exact ⟨⟨d,fin,emb,eq,null,w,pin,rest,read,stat,ρ,hρ⟩⟩

theorem old_box (v : events (residual (World Z))) (ne : v ≠ ⊥) :
    ∃ q : Box Z, q.region.Nonempty ∧ old ⟨q.region,q.isOpen⟩ ≤ v := by
  obtain ⟨s,ms,rfl⟩ := event_rep _ v
  obtain ⟨U,hu,eq⟩ := ms.residualEq_isOpen
  have nz : U.Nonempty := by
    by_contra no
    apply ne
    apply le_bot_iff.mp
    change event _ s ms ≤ event (residual (World Z)) _ MeasurableSet.empty
    rw [event_le]
    filter_upwards [eq] with x hx
    exact fun h => (no ⟨x,hx.mp h⟩).elim
  obtain ⟨_,⟨q,rfl,hq⟩,le⟩ := basic_dense _ hu nz
  refine ⟨q,hq,(event_le _).mpr ?_⟩
  filter_upwards [eq] with x hx
  exact fun h => hx.mpr (le h)

include hb in
/-- Every family of states realizing the installation demands works
simultaneously for all positive elements of the completed old forest. -/
theorem forward_hit [Fintype ι] (F : ∀ n (c : Fin n → Cell), Apart c → Installed Z (law b a) c)
    (r : ι → Cell) (ne : (support r).Nonempty)
    (v : events (residual (World Z))) (hv : v ≠ ⊥) {ε : ENNReal} (pos : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → Cell) (hc : Apart c), 0 < n ∧ support c = support r ∧
      (∀ i, law b a (cyl (c i)) < ε) ∧ (F n c hc).state v ≠ ⊥ := by
  obtain ⟨q,hq,le⟩ := old_box v hv
  obtain ⟨n,c,t,hn,hc,cov,mesh,rows⟩ := fine_table b a hb r ne q pos
  let s := F n c hc
  obtain ⟨ht,V,hV,h⟩ := install_positive s.cover s.pieces q hq t rows
  have vn : V.Nonempty := by obtain ⟨_,_,z⟩ := hV; exact z
  let p : Mounted Z (Fin n) := (⟨V,basic_open V hV,vn⟩,⟨t,ht⟩)
  have hit := s.realize ⟨q.region,q.isOpen⟩ p (fun x hx z hz =>
    h x hx z hz _ (s.pin x z) (s.rest x z))
  have mono : Monotone s.state := fun _ _ l =>
    inf_eq_left.mp (by rw [← InfHomClass.map_inf,inf_eq_left.mpr l])
  exact ⟨n,c,hc,hn,cov,mesh,fun e => cone_pos p (bot_unique ((hit.trans (mono le)).trans_eq e))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.Birth
