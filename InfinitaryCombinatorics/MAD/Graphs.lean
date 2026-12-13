import InfinitaryCombinatorics.MAD.VanDouwen

/-! The graph formulation of van Douwen maximality. Adding the vertical
lines converts the partial-function test to ordinary MAD maximality. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants
variable {A B : Set (Set ℕ)} {s : Set ℕ}

variable {F : Set (ℕ → ℕ)}

theorem VanDouwen.partial (h : VanDouwen F) (hs : s.Infinite) (f : s → ℕ) :
    ∃ g ∈ F, {n : s | f n = g n.val}.Infinite := by
  let u := Function.extend (Subtype.val : s → ℕ) f (fun _ => 0)
  obtain ⟨g,hg,he⟩ := h.2 s hs u
  refine ⟨g,hg,fun hf => he ((hf.image Subtype.val).subset ?_)⟩
  intro n hn
  let x : s := ⟨n,hn.1⟩
  have eq : u x.val = f x := Subtype.val_injective.extend_apply _ _ _
  exact ⟨x,eq.symm.trans hn.2,rfl⟩

def graph (f : ℕ → ℕ) := {p : ℕ × ℕ | p.2 = f p.1}
def column (n : ℕ) := {p : ℕ × ℕ | p.1 = n}
def withColumns (F : Set (ℕ → ℕ)) := graph '' F ∪ range column

theorem graph_injective : Function.Injective graph := by
  intro f g h
  funext n
  exact show (n,f n) ∈ graph g from h ▸ (show (n,f n) ∈ graph f from rfl)

theorem column_injective : Function.Injective column := by
  intro n m h
  exact show (n,0) ∈ column m from h ▸ (show (n,0) ∈ column n from rfl)

theorem withColumns_ad (h : F.Pairwise ED) : R0.AlmostDisjoint (withColumns F) := by
  have cross (f n) : (graph f ∩ column n).Finite := by
    apply (finite_singleton (n,f n)).subset
    rintro ⟨i,j⟩ ⟨(h : j = f i),(e : i = n)⟩
    exact Prod.ext e (h.trans (congrArg _ e))
  refine ⟨(infinite_range_of_injective column_injective).mono subset_union_right,?_,?_⟩
  · rintro _ (⟨f,_,rfl⟩ | ⟨n,rfl⟩)
    · exact (infinite_range_of_injective (f := fun k => (k,f k))
        (fun _ _ e => (Prod.mk.inj e).1)).mono (by rintro _ ⟨k,rfl⟩; exact rfl)
    · exact (infinite_range_of_injective (f := fun k : ℕ => (n,k))
        (fun _ _ e => (Prod.mk.inj e).2)).mono (by rintro _ ⟨k,rfl⟩; exact rfl)
  · rintro _ (⟨f,hf,rfl⟩ | ⟨n,rfl⟩) _ (⟨g,hg,rfl⟩ | ⟨m,rfl⟩) hn
    · have he := h hf hg (fun e => hn (congrArg graph e))
      apply (he.image (fun k => (k,f k))).subset
      exact fun p hp => ⟨p.1,hp.1.symm.trans hp.2,Prod.ext rfl hp.1.symm⟩
    · exact cross _ _
    · rw [inter_comm]
      exact cross _ _
    · exact finite_empty.subset (fun _ hp =>
        (hn (congrArg column (hp.1.symm.trans hp.2))).elim)

theorem vanDouwen_iff_graph_mad : VanDouwen F ↔ MAD (withColumns F) := by
  constructor
  · intro h
    refine ⟨withColumns_ad h.1,fun t ht => ?_⟩
    by_cases hs : (Prod.fst '' t).Infinite
    · have sel (n : ℕ) : ∃ m, n ∈ Prod.fst '' t → (n,m) ∈ t := by
        by_cases hn : n ∈ Prod.fst '' t
        · obtain ⟨⟨k,m⟩,hk,rfl⟩ := hn
          exact ⟨m,fun _ => hk⟩
        exact ⟨0,fun e => (hn e).elim⟩
      choose f hf using sel
      obtain ⟨g,hg,hi⟩ := h.2 _ hs f
      exact ⟨graph g,Or.inl (mem_image_of_mem _ hg),fun he =>
        hi ((he.image Prod.fst).subset (fun n hn => ⟨(n,f n),⟨hf n hn.1,hn.2⟩,rfl⟩))⟩
    · by_contra hn
      apply ht
      apply ((not_infinite.mp hs).biUnion (fun n _ => show (t ∩ column n).Finite from
        not_infinite.mp fun hi => hn ⟨_,Or.inr (mem_range_self n),hi⟩)).subset
      exact fun p hp => mem_iUnion₂.mpr ⟨p.1,mem_image_of_mem _ hp,hp,rfl⟩
  · intro h
    constructor
    · intro f hf g hg ne
      have he := h.1.2.2 (graph f) (Or.inl (mem_image_of_mem _ hf))
        (graph g) (Or.inl (mem_image_of_mem _ hg)) (graph_injective.ne ne)
      exact (he.image Prod.fst).subset fun n hn => ⟨(n,f n),⟨rfl,hn⟩,rfl⟩
    · intro s hs f
      obtain ⟨_,⟨g,hg,rfl⟩ | ⟨n,rfl⟩,hi⟩ := h.2 _
        (hs.image (show Function.Injective (fun n => (n,f n)) from fun _ _ e =>
          (Prod.mk.inj e).1).injOn)
      · refine ⟨g,hg,fun hf => hi ((hf.image (fun n => (n,f n))).subset ?_)⟩
        rintro _ ⟨⟨i,h,rfl⟩,he⟩
        exact ⟨i,⟨h,he⟩,rfl⟩
      · exfalso
        apply hi
        apply (finite_singleton (n,f n)).subset
        rintro _ ⟨⟨i,_,rfl⟩,(e : i = n)⟩
        exact Prod.ext e (congrArg f e)

end InfinitaryCombinatorics.MADTheory
