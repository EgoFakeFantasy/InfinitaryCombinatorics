import Formalizations.MeetingMAD.OrderedParts

namespace Formalizations.MeetingMAD

open Set

abbrev BoxTuple := List (Finset ℕ)

def BoxMember (ks : List ℕ) (pools : BoxTuple) (tuple : BoxTuple) : Prop :=
  PartsSizes ks tuple ∧ PartsSubset tuple pools

def CompleteBox (ks : List ℕ) (pools : BoxTuple) (A : Set BoxTuple) : Prop :=
  ∀ tuple, BoxMember ks pools tuple → tuple ∈ A

def mapParts : List (ℕ ↪ ℕ) → BoxTuple → BoxTuple
  | f :: fs, A :: As => A.map f :: mapParts fs As
  | _, _ => []

theorem PartsSizes.length_eq {ks : List ℕ} {As : BoxTuple} (h : PartsSizes ks As) :
    ks.length = As.length := by
  induction ks generalizing As with
  | nil => cases As <;> simp [PartsSizes] at *
  | cons k ks ih =>
    cases As with
    | nil => exact False.elim h
    | cons A As => simp [ih h.2]

theorem PartsSubset.length_eq {As Bs : BoxTuple} (h : PartsSubset As Bs) :
    As.length = Bs.length := by
  induction As generalizing Bs with
  | nil => cases Bs <;> simp [PartsSubset] at *
  | cons A As ih =>
    cases Bs with
    | nil => exact False.elim h
    | cons B Bs => simp [ih h.2]

theorem PartsSubset.trans {As Bs Cs : BoxTuple} (hAB : PartsSubset As Bs)
    (hBC : PartsSubset Bs Cs) : PartsSubset As Cs := by
  induction As generalizing Bs Cs with
  | nil =>
    cases Bs with
    | nil => exact hBC
    | cons B Bs => exact False.elim hAB
  | cons A As ih =>
    cases Bs with
    | nil => exact False.elim hAB
    | cons B Bs =>
      cases Cs with
      | nil => exact False.elim hBC
      | cons C Cs => exact ⟨hAB.1.trans hBC.1,ih hAB.2 hBC.2⟩

theorem mapParts_sizes {ks : List ℕ} {As : BoxTuple} {fs : List (ℕ ↪ ℕ)}
    (hA : PartsSizes ks As) (hlen : fs.length = ks.length) :
    PartsSizes ks (mapParts fs As) := by
  induction ks generalizing As fs with
  | nil => cases As <;> simp [PartsSizes] at *; simp [mapParts,PartsSizes]
  | cons k ks ih =>
    cases As with
    | nil => exact False.elim hA
    | cons A As =>
      cases fs with
      | nil => simp at hlen
      | cons f fs =>
        exact ⟨by simpa only [Finset.card_map] using hA.1,
          ih hA.2 (by simpa using hlen)⟩

theorem finite_map_preimage (f : ℕ ↪ ℕ) {A B : Finset ℕ} (h : B ⊆ A.map f) :
    ∃ C ⊆ A, C.map f = B ∧ C.card = B.card := by
  classical
  let C := A.filter (fun x => f x ∈ B)
  have hEq : C.map f = B := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
      exact (Finset.mem_filter.mp hx).2
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp (h hy)
      exact Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hy⟩,rfl⟩
  exact ⟨C,Finset.filter_subset _ _,hEq,by rw [← hEq,Finset.card_map]⟩

theorem mapParts_preimage {ks : List ℕ} {fs : List (ℕ ↪ ℕ)}
    {As Bs : BoxTuple} (hA : As.length = ks.length) (hf : fs.length = ks.length)
    (hB : PartsSizes ks Bs) (hsub : PartsSubset Bs (mapParts fs As)) :
    ∃ Cs, PartsSizes ks Cs ∧ PartsSubset Cs As ∧ mapParts fs Cs = Bs := by
  induction ks generalizing fs As Bs with
  | nil =>
    have hAs : As = [] := List.length_eq_zero_iff.mp (by simpa using hA)
    have hfs : fs = [] := List.length_eq_zero_iff.mp (by simpa using hf)
    have hBs : Bs = [] := List.length_eq_zero_iff.mp (by simpa using hB.length_eq.symm)
    subst As; subst fs; subst Bs
    exact ⟨[],trivial,trivial,rfl⟩
  | cons k ks ih =>
    cases As with
    | nil => simp at hA
    | cons A As =>
      cases fs with
      | nil => simp at hf
      | cons f fs =>
        cases Bs with
        | nil => exact False.elim hB
        | cons B Bs =>
          obtain ⟨C,hC,hCB,hcard⟩ := finite_map_preimage f hsub.1
          obtain ⟨Cs,hCs,hsubCs,hmapCs⟩ :=
            ih (by simpa using hA) (by simpa using hf) hB.2 hsub.2
          exact ⟨C::Cs,⟨hcard.trans hB.1,hCs⟩,⟨hC,hsubCs⟩,by
            simp only [mapParts,hCB,hmapCs]⟩

/-- The independent coordinate maps from one artificial vertex pool into
the actual finite box pools. -/
def CoordMaps : List ℕ → List (ℕ ↪ ℕ) → Finset ℕ → BoxTuple → Prop
  | [], [], _, [] => True
  | _ :: ks, f :: fs, V, U :: Us => V.map f ⊆ U ∧ CoordMaps ks fs V Us
  | _, _, _, _ => False

theorem CoordMaps.length_eq {ks : List ℕ} {fs : List (ℕ ↪ ℕ)} {V : Finset ℕ}
    {Us : BoxTuple} (h : CoordMaps ks fs V Us) : fs.length = ks.length := by
  induction ks generalizing fs Us with
  | nil => cases fs <;> simp [CoordMaps] at *
  | cons k ks ih =>
    cases fs with
    | nil => exact False.elim h
    | cons f fs =>
      cases Us with
      | nil => exact False.elim h
      | cons U Us => simp [ih h.2]

theorem mapParts_into {ks : List ℕ} {fs : List (ℕ ↪ ℕ)} {V : Finset ℕ}
    {As Us : BoxTuple} (h : CoordMaps ks fs V Us) (hs : PartsSizes ks As)
    (hsub : partsUnion As ⊆ V) : PartsSubset (mapParts fs As) Us := by
  induction ks generalizing fs As Us with
  | nil =>
    cases fs <;> cases As <;> cases Us <;> simp [CoordMaps,PartsSizes,mapParts,PartsSubset] at *
  | cons k ks ih =>
    cases fs with
    | nil => exact False.elim h
    | cons f fs =>
      cases As with
      | nil => exact False.elim hs
      | cons A As =>
        cases Us with
        | nil => exact False.elim h
        | cons U Us =>
          exact ⟨(Finset.map_subset_map.mpr (Finset.subset_union_left.trans hsub)).trans h.1,
            ih h.2 hs.2 (Finset.subset_union_right.trans hsub)⟩

/-- Group the sorted artificial edge according to the fixed arity
signature and map the pieces independently. -/
noncomputable def groupedMap (ks : List ℕ) (fs : List (ℕ ↪ ℕ))
    (e : Finset ℕ) : BoxTuple :=
  mapParts fs (orderedParts ks e)

theorem groupedMap_member {ks : List ℕ} {fs : List (ℕ ↪ ℕ)} {V : Finset ℕ}
    {Us : BoxTuple} (h : CoordMaps ks fs V Us) {e : Finset ℕ}
    (he : e ∈ edgeDomain ks.sum V) : BoxMember ks Us (groupedMap ks fs e) := by
  have hparts := orderedParts_valid ks e he.2
  have hsize := validParts_sizes hparts
  refine ⟨mapParts_sizes hsize h.length_eq,mapParts_into h hsize ?_⟩
  rw [validParts_union_eq hparts]
  exact he.1

/-- A large artificial clique contains a genuine complete finite product
box. The separated pools ensure the grouped edge decodes the exact
desired tuple, not merely a coordinatewise approximation. -/
theorem groupedMap_box (ks : List ℕ) (fs : List (ℕ ↪ ℕ)) (X : Finset ℕ)
    (hlen : fs.length = ks.length) (k : ℕ) (hX : ks.length * k ≤ X.card) :
    ∃ pools, PartsSizes (List.replicate ks.length k) pools ∧
      CompleteBox ks pools (groupedMap ks fs '' edgeDomain ks.sum X) := by
  have hsum : (List.replicate ks.length k).sum ≤ X.card := by
    simpa [List.sum_replicate, nsmul_eq_mul] using hX
  obtain ⟨As,hA,hsep,hAX⟩ := exists_separated_parts (List.replicate ks.length k) X hsum
  have hlenA : As.length = ks.length := by simpa using hA.length_eq.symm
  refine ⟨mapParts fs As,mapParts_sizes hA (by simpa using hlen),?_⟩
  intro B hB
  obtain ⟨Cs,hCs,hsub,hmap⟩ := mapParts_preimage hlenA hlen hB.1 hB.2
  have hsepC := hsep.restrict hsub
  let e := partsUnion Cs
  have he : e ∈ edgeDomain ks.sum X := ⟨(partsUnion_mono hsub).trans hAX,partsUnion_card hCs hsepC⟩
  exact ⟨e,he,by unfold groupedMap; rw [orderedParts_union hCs hsepC,hmap]⟩

/-- Embed an initial numerical pool into any finite physical pool of at
least that size, extending injectively to the whole natural domain. -/
theorem exists_range_embedding (N : ℕ) (V : Finset ℕ) (hV : N ≤ V.card) :
    ∃ f : ℕ ↪ ℕ, (Finset.range N).map f ⊆ V := by
  classical
  obtain ⟨U,hUV,hU⟩ := Finset.exists_subset_card_eq hV
  let e : Fin N ≃ ↥U := (U.equivFinOfCardEq hU).symm
  let M := U.sup id + 1
  let f : ℕ → ℕ := fun n => if hn : n < N then (e ⟨n,hn⟩).val else M+n
  have hf : Function.Injective f := by
    intro x y hxy
    by_cases hx : x < N <;> by_cases hy : y < N
    · simp only [f,dite_eq_left hx,dite_eq_left hy] at hxy
      exact congrArg Fin.val (e.injective (Subtype.ext hxy))
    · simp only [f,dite_eq_left hx,dite_eq_right hy] at hxy
      have hle := Finset.le_sup (f := id) (e ⟨x,hx⟩).property
      simp only [id_eq] at hle
      dsimp [M] at hxy
      omega
    · simp only [f,dite_eq_right hx,dite_eq_left hy] at hxy
      have hle := Finset.le_sup (f := id) (e ⟨y,hy⟩).property
      simp only [id_eq] at hle
      dsimp [M] at hxy
      omega
    · simp only [f,dite_eq_right hx,dite_eq_right hy] at hxy
      omega
  refine ⟨⟨f,hf⟩,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
  have hxN := Finset.mem_range.mp hx
  apply hUV
  change f x ∈ U
  simpa [f,hxN] using (e ⟨x,hxN⟩).property

theorem exists_coordMaps (ks : List ℕ) (pools : BoxTuple) (N K : ℕ)
    (hNK : N ≤ K) (h : PartsSizes (List.replicate ks.length K) pools) :
    ∃ fs, CoordMaps ks fs (Finset.range N) pools := by
  induction ks generalizing pools with
  | nil =>
    cases pools with
    | nil => exact ⟨[],trivial⟩
    | cons U Us => exact False.elim h
  | cons k ks ih =>
    cases pools with
    | nil => exact False.elim h
    | cons U Us =>
      have h' : U.card = K ∧ PartsSizes (List.replicate ks.length K) Us := h
      obtain ⟨f,hf⟩ := exists_range_embedding N U (by rw [h'.1]; exact hNK)
      obtain ⟨fs,hfs⟩ := ih Us h'.2
      exact ⟨f::fs,hf,hfs⟩

def HasBox (ks : List ℕ) (k : ℕ) (A : Set BoxTuple) : Prop :=
  ∃ pools, PartsSizes (List.replicate ks.length k) pools ∧ CompleteBox ks pools A

def BoxPositive (ks : List ℕ) (A : Bank BoxTuple) : Prop :=
  ∀ K N : ℕ, ∃ n ≥ N, ∃ k > K, HasBox ks k (A n)

def BoxSmall (ks : List ℕ) (A : Bank BoxTuple) : Prop :=
  ∃ K N : ℕ, ∀ n ≥ N, ∀ k > K, ¬HasBox ks k (A n)

theorem HasBox.mono {ks k A B} (h : HasBox ks k A) (hAB : A ⊆ B) :
    HasBox ks k B := by
  obtain ⟨U,hU,hA⟩ := h
  exact ⟨U,hU,fun t ht => hAB (hA t ht)⟩

theorem boxPositive_iff_not_small (ks : List ℕ) (A : Bank BoxTuple) :
    BoxPositive ks A ↔ ¬BoxSmall ks A := by
  simp only [BoxPositive,BoxSmall]
  push Not
  rfl

/-- Finite product Ramsey, derived from the exact grouped-edge map, yields
the finite-union ideal law for all fixed box signatures. -/
theorem boxSmall_union (ks : List ℕ) (A B : Bank BoxTuple)
    (hA : BoxSmall ks A) (hB : BoxSmall ks B) :
    BoxSmall ks (fun n => A n ∪ B n) := by
  classical
  obtain ⟨KA,NA,hNA⟩ := hA
  obtain ⟨KB,NB,hNB⟩ := hB
  let k := max KA KB + 1
  obtain ⟨N,hN⟩ := finite_ramsey_nat (γ := Bool) ks.sum (ks.length*k)
  refine ⟨N,max NA NB,fun n hn l hl hbox => ?_⟩
  obtain ⟨pools,hp,hbox⟩ := hbox
  obtain ⟨fs,hfs⟩ := exists_coordMaps ks pools N l (by omega) hp
  let g := groupedMap ks fs
  obtain ⟨X,hX,hcard,a,ha⟩ := hN (fun e => if g e ∈ A n then true else false)
  obtain ⟨U,hU,hboxU⟩ := groupedMap_box ks fs X hfs.length_eq k (by omega)
  cases a
  · apply hNB n (by omega) k (by dsimp [k]; omega)
    refine ⟨U,hU,?_⟩
    intro t ht
    obtain ⟨e,he,rfl⟩ := hboxU t ht
    have hcol := ha e he.1 he.2
    have hnot : g e ∉ A n := by
      intro h
      simp [h] at hcol
    exact (hbox (g e) (groupedMap_member hfs ⟨he.1.trans hX,he.2⟩)).resolve_left hnot
  · apply hNA n (by omega) k (by dsimp [k]; omega)
    refine ⟨U,hU,?_⟩
    intro t ht
    obtain ⟨e,he,rfl⟩ := hboxU t ht
    have hcol := ha e he.1 he.2
    by_contra hnot
    simp at hcol
    exact hnot hcol

theorem directed_image_between {α β : Type*} {F : Set (Bank α)}
    (hF : CountablyDirected F) (φ : Bank α → Bank β)
    (hm : ∀ A B, TailSubset A B → TailSubset (φ A) (φ B)) :
    CountablyDirected (φ '' F) := by
  classical
  intro f hf
  choose g hg he using hf
  obtain ⟨U,hU,hup⟩ := hF g hg
  refine ⟨φ U,⟨U,hU,rfl⟩,fun i => ?_⟩
  rw [← he i]
  exact hm _ _ (hup i)
/-- Full hereditary internally-directed escape for every fixed finite
multisorted complete-box signature of positive total arity. No bound on
the cardinality of the actual family occurs. -/
theorem mixed_box_robust_directed_escape (ks : List ℕ) (hks : 0 < ks.sum)
    (R : Bank BoxTuple) (hR : BoxPositive ks R)
    (F : Set (Bank BoxTuple)) (hF : CountablyDirected F) (hs : ∀ A ∈ F, BoxSmall ks A) :
    ∃ T, (∀ n, T n ⊆ R n) ∧ BoxPositive ks T ∧ ∀ A ∈ F, TailDisjoint T A := by
  classical
  choose row hrow size hsize pools hpools hcomplete using hR
  let idx : ℕ → ℕ := Nat.rec (row 0 0) (fun j v => row (j+1) (v+1))
  let arg : ℕ → ℕ := fun j => match j with
    | 0 => 0
    | i+1 => idx i + 1
  have hidx (j : ℕ) : idx j = row j (arg j) := by cases j <;> rfl
  have hstrict : StrictMono idx := strictMono_nat_of_lt_succ (fun j => by
    rw [hidx (j+1)]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (hrow (j+1) (arg (j+1))))
  let k := fun j => size j (arg j)
  let U := fun j => pools j (arg j)
  have hk (j : ℕ) : j < k j := hsize j (arg j)
  have hU (j : ℕ) : PartsSizes (List.replicate ks.length (k j)) (U j) :=
    hpools j (arg j)
  have hRU (j : ℕ) : CompleteBox ks (U j) (R (idx j)) := by
    rw [hidx]
    exact hcomplete j (arg j)
  choose fs hfs using (fun j => exists_coordMaps ks (U j) (k j) (k j) le_rfl (hU j))
  let V : VertexBank := fun j => Finset.range (k j)
  let g : ℕ → Finset ℕ → BoxTuple := fun j => groupedMap ks (fs j)
  let φ : Bank BoxTuple → Bank (Finset ℕ) := fun A j =>
    { e ∈ edgeDomain ks.sum (V j) | g j e ∈ A (idx j) }
  have hmono : ∀ A B, TailSubset A B → TailSubset (φ A) (φ B) := by
    intro A B hab
    obtain ⟨N,hN⟩ := hab
    exact ⟨N,fun j hj e he => ⟨he.1,hN (idx j) (hj.trans (hstrict.id_le j)) he.2⟩⟩
  have hgV : Growing V := by
    intro K N
    let j := max K N
    refine ⟨j,le_max_right _ _,?_⟩
    change K < (Finset.range (k j)).card
    rw [Finset.card_range]
    exact lt_of_le_of_lt (le_max_left _ _) (hk j)
  have hadm : ∀ A ∈ φ '' F, Admissible (fun j => edgeDomain ks.sum (V j)) A := by
    rintro _ ⟨A,hA,rfl⟩ j e he
    exact he.1
  have hsmall : ∀ A ∈ φ '' F, Small (fun j => cliqueRank ks.sum (V j)) A := by
    rintro _ ⟨A,hA,rfl⟩
    obtain ⟨K,N,hN⟩ := hs A hA
    refine ⟨ks.length*(K+1),N,fun j hj => ?_⟩
    apply cliqueRank_le_iff.mpr
    intro X hXV hX
    by_contra! hcard
    obtain ⟨p,hp,hbox⟩ := groupedMap_box ks (fs j) X (hfs j).length_eq
      (K+1) (by omega)
    apply hN (idx j) (hj.trans (hstrict.id_le j)) (K+1) (by omega)
    refine ⟨p,hp,fun t ht => ?_⟩
    obtain ⟨e,he,rfl⟩ := hbox t ht
    exact (hX e he.1 he.2).2
  obtain ⟨S,hS,hpos,hdis⟩ := clique_directed_escape ks.sum hks V hgV
    (φ '' F) (directed_image_between hF φ hmono) hadm hsmall
  let T : Bank BoxTuple := fun n => {t | ∃ j, idx j = n ∧ t ∈ g j '' S j}
  refine ⟨T,?_,?_,?_⟩
  · intro n t ht
    obtain ⟨j,rfl,e,he,rfl⟩ := ht
    exact hRU j _ (groupedMap_member (hfs j) (hS j he))
  · intro K N
    obtain ⟨j,hj,hbig⟩ := hpos (ks.length*(K+1)) N
    change ks.length*(K+1) < cliqueRank ks.sum (V j) (S j) at hbig
    obtain ⟨X,hXV,hX,hcard⟩ := exists_cliqueRank_witness (by exact lt_of_le_of_lt (Nat.zero_le _) hbig)
    obtain ⟨p,hp,hbox⟩ := groupedMap_box ks (fs j) X (hfs j).length_eq
      (K+1) (by omega)
    refine ⟨idx j,hj.trans (hstrict.id_le j),K+1,by omega,p,hp,?_⟩
    intro t ht
    obtain ⟨e,he,rfl⟩ := hbox t ht
    exact ⟨j,rfl,e,hX e he.1 he.2,rfl⟩
  · intro A hA
    obtain ⟨N,hN⟩ := hdis (φ A) ⟨A,hA,rfl⟩
    refine ⟨idx N,fun n hn => Set.disjoint_left.mpr ?_⟩
    intro t ht hAt
    obtain ⟨j,rfl,e,he,rfl⟩ := ht
    have hj : N ≤ j := by
      by_contra! hh
      exact not_lt_of_ge hn (hstrict hh)
    exact Set.disjoint_left.mp (hN j hj) he ⟨hS j he,hAt⟩

end Formalizations.MeetingMAD