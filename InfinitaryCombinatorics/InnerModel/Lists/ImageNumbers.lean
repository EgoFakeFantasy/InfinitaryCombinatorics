import InfinitaryCombinatorics.InnerModel.Lists.RegularComparison
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection

/-! # Images of small ordinals under a comparison map

The numbering need not be in the range. Reflect existence of an
injection, push the reflected witness forward, and then fix the
whole initial segment, including its endpoint.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {χ b B Y X U A j f d q p μ β y R J H i : M.Domain}

theoremₛ image_number (emb : Spred_s1_emb_d I Y U X A j)
    (ty : M.TransitiveSet Y) (tx : M.TransitiveSet X)
    (cc : Rd_entry_d χ χ j) (Bb : Rd_entry_d B b j)
    (fx : M.mem f X) (inj : M.IsSetInjectionFromTo I f b χ) :
    ∃ g h, Rd_entry_d g h j ∧ M.IsSetInjectionFromTo I h b χ := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ set! (f b χ) ⟪⌜co_inj0_m⌝ₚ(b,χ,f)⟫
    delta0 := deltaₛ co_inj0_delta_l .. }
  let ρ (u : M.Domain) : Env M 2 := ⟨fun t => [u,χ].get t,fun _ => u⟩
  have sat u h : φ.denote (ρ u) h ↔ Co_inj0_d u χ h := readₛ co_inj0_sat_l Z.1 ..
  have eq := emb.exists_l k ty tx φ (ρ B) (ρ b) (by rowₛ [Bb,cc])
  haveₛ⟨g,gy,read⟩ := eq.mpr ⟨f,fx,(sat ..).mpr ((co_inj0_iff_l k).mpr inj)⟩
  have map := emb.bounded_l k ty tx
  haveₛ⟨h,_,gh⟩ := map.inject.1.2.2 _ gy
  refine ⟨g,h,gh,(co_inj0_iff_l k).mp ?_⟩
  have num := (sat ..).mp read
  transferₛ from num via map.delta using [Bb,cc,gh,co_inj0_delta_l] reading co_inj0_sat_l

theoremₛ ContainsRows.fixed (all : ContainsRows (M := M) χ μ J R β X)
    (rows : RegionCharts k χ μ H J R)
    (emb : Spred_s1_emb_d I Y U X A j) (ty : M.TransitiveSet Y) (tx : M.TransitiveSet X)
    (low : ∀ x, M.mem x χ → Rd_entry_d x x j) (cc : Rd_entry_d χ χ j)
    (ob : M.IsOrdinal β) (bb : M.mem b β) (cb : M.mem χ b) (Bb : Rd_entry_d B b j) :
    Rd_entry_d b b j ∧ ∀ x, M.mem x b → Rd_entry_d x x j := by
  haveₛ⟨_,⟨f,fx,bf⟩,_⟩ := all b bb cb
  haveₛ⟨g,h,gh,inj⟩ := image_number Z emb ty tx cc Bb fx (rows.2.2.1 b f bf)
  exact Numbers.fixed Z (.inl inj) (emb.bounded_l k ty tx) ty (ob.mem bb).transitive Bb gh low

theoremₛ image_value (map : Ra_delta_map_d k Y X j) (ty : M.TransitiveSet Y)
    (dm : Rd_entry_d d μ j) (pq : Rd_entry_d p q j)
    (single : ∀ x y z, Rd_entry_d x y q → Rd_entry_d x z q → y = z)
    {x : M.Domain} (xx : Rd_entry_d x x j) (ym : M.mem y μ) (xy : Rd_entry_d x y q) :
    ∃ z, Rd_entry_d z y j := by
  haveₛ⟨z,zd,xz⟩ := (value_iff Z map dm xx pq).mpr ⟨y,ym,xy⟩
  haveₛ⟨u,_,zu⟩ := map.inject.1.2.2 z (ty _ (map.inject.1.input_mem_of_pairMember dm) _ zd)
  have xu : Rd_entry_d x u q := by
    transferₛ from xz via map.delta using [xx,zu,pq,rd_entry0_delta_l] reading rd_entry0_sat_l
  exact ⟨z,single x u y xu xy ▸ zu⟩

theoremₛ ContainsRows.reaches (all : ContainsRows (M := M) χ μ J R β X)
    (rows : RegionCharts k χ μ H J R)
    (emb : Spred_s1_emb_d I Y U X A j) (ty : M.TransitiveSet Y) (tx : M.TransitiveSet X)
    (low : ∀ x, M.mem x χ → Rd_entry_d x x j) (cc : Rd_entry_d χ χ j)
    (dm : Rd_entry_d d μ j) (pq : Rd_entry_d p q j)
    (ob : M.IsOrdinal β) (cb : M.mem χ β) (bm : M.mem β μ) (om : M.IsOrdinal μ)
    (bb : M.mem b β) (hb : M.mem χ b) (Bb : Rd_entry_d B b j)
    (single : ∀ x y z, Rd_entry_d x y q → Rd_entry_d x z q → y = z)
    (ib : M.mem i b)
    (un : ¬ ∃ t, M.mem t β ∧ ∀ x, M.mem x i → ∀ y, M.mem y β → Rd_entry_d x y q → M.mem y t) :
    ¬ M.mem d β := by
  intro db
  have map := emb.bounded_l k ty tx
  have fix := (all.fixed Z rows emb ty tx low cc ob bb hb Bb).2
  apply un
  refine ⟨d,db,?_⟩
  intro x xi y yb xy
  have xx := fix x ((ob.mem bb).transitive _ ib _ xi)
  have ym := om.transitive _ bm _ yb
  haveₛ⟨z,zy⟩ := image_value Z map ty dm pq single xx ym xy
  have yy : Rd_entry_d y y j := by
    rcases ob.compare_eq_l Z.1 cb yb with eq | lt | gt
    · subst y; exact cc
    · exact (all.fixed Z rows emb ty tx low cc ob yb lt zy).1
    · exact low _ gt
  transferₛ from ym via map.delta using [yy,dm] reading Formula.satisfies_mem_iff

end InfinitaryCombinatorics.DoddJensen.Guessing
