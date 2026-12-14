import InfinitaryCombinatorics.PCF.Covering

/-! Turning cofinal families on small supports into covering families.
The cofinality of each large cell is represented only once. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X I Y : Type u} {κ θ σ M : Cardinal.{u}}

theorem cell_filtration (C : Set X) (h : ℵ₀ ≤ #C) (ρ : Cardinal.{u})
    (he : ρ = (#C).ord.cof) :
    ∃ P : Point ρ → Set X, (∀ i, #(P i) < #C) ∧
      ∀ x ∈ C, ∃ i, ∀ j ≥ i, x ∈ P j := by
  obtain ⟨q,hq,hc⟩ := fundamental (T := Point #C) (he.trans (Ordinal.cof_toType _).symm)
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_ord_toType #C)
  refine ⟨fun i => (fun y => (e y).val) '' Iic (q i),fun i => mk_image_le.trans_lt ?_,?_⟩
  · have h' : ℵ₀ ≤ #(Point #C) := h.trans_eq (mk_ord_toType _).symm
    exact (mk_Iic_lt (q i) (by simp [Point]) h').trans_eq (mk_ord_toType _)
  · intro x hx
    obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := hc y
    exact ⟨i,fun j hj => ⟨y,hi.trans (hq.monotone hj),congrArg Subtype.val hy⟩⟩

theorem gamma_select {a : I → Cardinal.{u}} {D : Set (Section a)}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, θ < a i) (hc : GammaCofinal a θ σ D)
    (hy : #Y ≤ θ) (p : Y → I) (v : ∀ y, Point (a (p y))) :
    ∃ F : Set D, #F < σ ∧ ∀ y, ∃ d ∈ F, v y ≤ d.val (p y) := by
  have bound (k : I) : ∃ b : Point (a k), ∀ (i : Y) (hi : p i = k), (hi ▸ v i) < b := by
    let e : {i : Y // p i = k} → Point (a k) := fun i => i.2 ▸ v i.1
    obtain ⟨b,hb⟩ := strict_bound (hr k) ((mk_subtype_le _).trans_lt (hy.trans_lt (hp k))) e
    exact ⟨b,fun i hi => hb ⟨i,hi⟩⟩
  choose g hg using bound
  obtain ⟨F,hF,h⟩ := hc g (range p) (mk_range_le.trans hy)
  refine ⟨F,hF,fun y => ?_⟩
  obtain ⟨d,hd,he⟩ := h _ (mem_range_self y)
  exact ⟨d,hd,(hg (p y) y rfl).le.trans he⟩

/-! Generic refinement by products of the distinct large cell
cofinalities. This works for simultaneous lists with their own ideals,
not just for subsets of bounded cardinality. -/
section Lists
variable {T : Type u} {Y' : T → Type u} {J : ∀ t, Ideal (Y' t)} {g : ∀ t, Y' t → X}

def ListSelect {T : Type u} {Y' : T → Type u} (J : ∀ t, Ideal (Y' t))
    (a : I → Cardinal.{u}) (σ : Cardinal.{u}) (D : Set (Section a)) : Prop :=
  ∀ (t : T) (Z : Set (Y' t)) (p : Z → I) (v : ∀ z, Point (a (p z))),
    ∃ F : Set D, #F < σ ∧ (J t).Eventually fun y =>
      ∀ h : y ∈ Z, ∃ d ∈ F, v ⟨y,h⟩ ≤ d.val (p ⟨y,h⟩)

theorem listCover_of_products (hk : ℵ₀ ≤ κ) (hl : κ < #X)
    (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hm : #X ≤ M)
    (hc : ∀ t, SetIdeal.CompleteBelow (J t) σ)
    (prod : ∀ (I : Type u) (a : I → Cardinal.{u}), #I ≤ κ → Function.Injective a →
      (∀ i, (a i).IsRegular) → (∀ i, κ < a i) → (∀ i, a i ≤ #X) →
        ∃ D : Set (Section a), #D ≤ M ∧ ListSelect J a σ D) :
    ListCoverBound J g κ σ M := by
  classical
  have hin := (hk.trans hl.le).trans hm
  apply listCover_of_reductions hk hs hu hin hc
  intro P
  let cf (C : Set X) := (#C).ord.cof
  let large := {C ∈ P.val | κ < cf C}
  have hlarge : #large ≤ κ := (mk_le_mk_of_subset (sep_subset _ _)).trans P.property
  obtain ⟨A,ha,hinj,hA⟩ := (show SurjOn cf large (cf '' large) from Subset.rfl).exists_subset_injOn_image_eq
  let a (i : A) := cf i.val
  have ha' (i : A) : κ < a i := (ha i.property).2
  have big (C : Set X) (h : C ∈ large) : κ < #C := h.2.trans_le (Ordinal.cof_ord_le _)
  have hr (i : A) : (a i).IsRegular :=
    isRegular_cof (Cardinal.isSuccLimit_ord (hk.trans (big _ (ha i.property)).le))
  have inj : Function.Injective a := fun x y h => Subtype.ext (hinj x.property y.property h)
  obtain ⟨D,hD,hd⟩ := prod A a ((mk_le_mk_of_subset ha).trans hlarge) inj hr ha'
    (fun i => (Ordinal.cof_ord_le _).trans (mk_set_le i.val))
  have lift (C : large) : ∃ i : A, a i = cf C.val := by
    have h : cf C.val ∈ cf '' A := hA.symm ▸ mem_image_of_mem cf C.property
    obtain ⟨B,hB,he⟩ := h
    exact ⟨⟨B,hB⟩,he⟩
  choose p he using lift
  choose L hL hl' using fun C : large =>
    cell_filtration C.val (hk.trans (big _ C.property).le) (a (p C)) (he C)
  let med := {C ∈ P.val | κ < #C ∧ cf C ≤ κ}
  choose R hR hr' using fun C : med =>
    cell_filtration C.val (hk.trans C.property.2.1.le) (cf C.val) rfl
  let pieces := ⋃ C : med, range (R C)
  have hpieces : #pieces ≤ κ := union_size hk
    ((mk_le_mk_of_subset (sep_subset _ _)).trans P.property)
    (fun C => mk_range_le.trans ((mk_ord_toType _).trans_le C.property.2.2))
  let base : Cells X κ := ⟨pieces,hpieces⟩
  let next (d : D) : Cells X κ := ⟨range fun C : large => L C (d.val (p C)),mk_range_le.trans hlarge⟩
  refine ⟨insert base (range next),?_,fun t => ?_⟩
  · exact mk_insert_le.trans ((add_le_add (mk_range_le.trans hD) le_rfl).trans_eq
      (add_one_eq hin))
  let Z := {z : Y' t | ∃ C : large, g t z ∈ C.val ∧ ∀ B ∈ P.val, g t z ∈ B → #C.val ≤ #B}
  choose c hc using fun z : Z => z.property
  choose v hv using fun z : Z => hl' (c z) (g t z.val) (hc z).1
  obtain ⟨F,hF,hsel⟩ := hd t Z (fun z => p (c z)) v
  refine ⟨insert base (next '' F),insert_subset_insert (image_subset_range _ _),
    mk_insert_le.trans_lt (add_one_lt_of_lt hs.aleph0_le (mk_image_le.trans_lt hF)),?_⟩
  apply (J t).eventually_mono hsel
  intro y hy C hC hxc hbig hleast
  by_cases h : κ < cf C
  · let z : Z := ⟨y,⟨C,hC,h⟩,hxc,hleast⟩
    obtain ⟨d,hd',hle⟩ := hy z.property
    refine ⟨next d,Or.inr (mem_image_of_mem _ hd'),_,mem_range_self (c z),hv z _ hle,?_⟩
    -- Only a least cell needs shrinking. Choose a large cell of least size.
    exact (hL (c z) _).trans_le ((hc z).2 C hC hxc)
  · let t : med := ⟨C,hC,hbig,le_of_not_gt h⟩
    obtain ⟨y,hy⟩ := hr' t _ hxc
    exact ⟨base,mem_insert _ _,R t y,mem_iUnion.mpr ⟨t,mem_range_self y⟩,
      hy y le_rfl,hR t y⟩

end Lists

theorem cover_of_gamma (hk : ℵ₀ ≤ κ) (ht : θ ≤ κ) (hl : κ < #X)
    (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hm : #X ≤ M)
    (hb : ∀ ν, κ < ν → ν ≤ #X → ∀ τ, GammaRep ν θ σ τ → τ ≤ M) :
    CoverBound X κ θ σ M := by
  classical
  have hin := (hk.trans hl.le).trans hm
  apply (listCover_exact X κ θ σ M).mp
  apply listCover_of_products hk hl hs hu hm (fun _ => complete_emptyOnly _ _)
  intro I a hi inj hr ha hb'
  have hp (i : I) : #I < a i := hi.trans_lt (ha i)
  rcases gamma_alternative hr hp hs hin θ with ⟨D,hD,hd⟩ | ⟨J,S,τ,hj,hc,hs',he,hlt,hτ,⟨s⟩⟩
  · refine ⟨D,hD,fun T Z p v => ?_⟩
    obtain ⟨F,hF,h⟩ := gamma_select hr (fun i => ht.trans_lt (ha i)) hd
      ((mk_set_le Z).trans T.property) p v
    exact ⟨F,hF,(Ideal.emptyOnly _).eventually_of_forall fun y hy => h ⟨y,hy⟩⟩
  obtain ⟨ν,hν,hle,hrep⟩ := extract_gamma hr inj ha hb' hj hc hs' he (hm.trans_lt hlt) hτ s
  exact (hlt.not_ge (hb ν hν hle τ hrep)).elim

end InfinitaryCombinatorics.PCF
