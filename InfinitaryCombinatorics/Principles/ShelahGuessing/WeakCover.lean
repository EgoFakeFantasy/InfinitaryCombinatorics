import InfinitaryCombinatorics.Principles.ShelahGuessing.FunctionHits
import InfinitaryCombinatorics.Principles.ShelahGuessing.LocalEquiv

/-! # From countable covering of a cofinal set to local guessing -/

namespace InfinitaryCombinatorics.ShelahGuessing

open Set Cardinal Ordinal
universe u
variable {χ : Cardinal.{u}}

/-- Use one small meeting family for every level. The map tested against
the family can repeat values because different levels use different
injections. Every covered point in the domain of the map is retained. -/
theorem W.to_G (hw : W χ) (hχ : ℵ₁ ≤ χ) (hh : H ℵ₁ χ) : G χ := by
  obtain ⟨D,C,hD,hC,hcov⟩ := hw
  have hk := aleph0_lt_aleph_one.le.trans hχ
  obtain ⟨H,hs,ht,hf⟩ := hh.hit_functions hk
  let g (x : Level χ) : Iio x ↪ Point χ :=
    Classical.choice ((level_size x).trans_eq (mk_ord_toType _).symm)
  let T (i : Level χ) (t : Set (Point χ)) :=
    ⋃ b : D i, pull (Iio b.val) (g b.val) t
  have hT (i) (t) (h : t ∈ H) : #(T i t) ≤ ℵ₀ :=
    union_le le_rfl (hD i).le fun b =>
      (pull_size _ (g b.val).injective _).trans (ht t h)
  let F := fun i => T i '' H
  have hF (i) : #(F i) < Order.succ χ :=
    (mk_image_le.trans hs).trans_lt (Order.lt_succ _)
  obtain ⟨P,B,hP,hB,hen⟩ := enumerate_lists (isRegular_succ hk)
    (hk.trans_lt (Order.lt_succ _)) F hF
  refine ⟨P,C ∩ B,hP,hC.inter (level_cof hk) hB,?_⟩
  intro γ hγ hc w hco hot
  obtain ⟨A,ha,he⟩ := hcov γ hγ.1 hc
  choose b hb hxb _ using fun x : w => ha.2.2 x.val (hco.1 x.property)
  let f (x : w) := g (b x) ⟨x.val,hxb x⟩
  obtain ⟨t,hmem,hbig⟩ := hf w f (size_of_type hot).ge
  obtain ⟨U,hu,hsize⟩ := le_mk_iff_exists_subset.mp hbig
  have hsmall : #(b '' U) ≤ ℵ₀ := mk_image_le.trans_eq hsize
  obtain ⟨V,hv,hvsize,hbv⟩ := extend_countable (image_subset_iff.mpr (fun x _ => hb x))
    hsmall (aleph0_lt_aleph_one.le.trans (hc.ge.trans ha.cof_le))
  obtain ⟨i,hi,_,hvi⟩ := he _ hv hvsize
  have hhits : Subtype.val '' U ⊆ T i t ∩ w := by
    rintro _ ⟨x,hx,rfl⟩
    have hbi := hvi (hbv (mem_image_of_mem b hx))
    exact ⟨mem_iUnion.mpr ⟨⟨b x,hbi⟩,⟨x.val,hxb x⟩,hu hx,rfl⟩,x.property⟩
  have hlo : ℵ₀ ≤ #(T i t ∩ w : Set (Level χ)) :=
    (hsize.ge.trans_eq (mk_image_eq Subtype.val_injective).symm).trans
      (mk_le_mk_of_subset hhits)
  have hcap : #(T i t ∩ w : Set (Level χ)) ≤ #(T i t) :=
    mk_le_mk_of_subset inter_subset_left
  have hcount := le_antisymm (hT i t hmem) (hlo.trans hcap)
  obtain ⟨j,hj,hjT⟩ := hen γ hγ.2 i hi (T i t) (mem_image_of_mem _ hmem) hcount
  exact ⟨j,hj,by rw [hjT]; exact le_antisymm (hcap.trans hcount.le) hlo⟩

theorem W.pr (hw : W χ) (hχ : ℵ₁ ≤ χ) (hh : H ℵ₁ χ) :
    Pr (Order.succ χ) ℵ₁ :=
  (hw.to_G hχ hh).pr hχ hh

end InfinitaryCombinatorics.ShelahGuessing
