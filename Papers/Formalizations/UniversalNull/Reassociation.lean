import Formalizations.UniversalNull.Square

/-! Functoriality of the complete embeddings used to insert a petal.
All Boolean maps below have actual graphs in the ground model. Pullback
along a rebracketing is onto, since every event is constant on singleton
fibres. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {A B E F G H I J K L S U W Y z : M.Domain}

variable {C O N Q u v : M.Domain}

theoremₛ iso_projection (iso : Iso_d pairs p D V E K f) :
    Projection_d pairs D V E K f := by
  refine ⟨iso.1.1.1,iso.1.2,fun x y u v xu yv => (iso.2.2 x y u v xu yv).mp,?_⟩
  intro x u xu v hv vu
  obtain_dep ⟨y,hy,yv⟩ := iso.1.2 v hv
  exact ⟨y,hy,(iso.2.2 y x v u yv xu).mpr vu,yv⟩

theoremₛ iso_complete (iso : Iso_d pairs p D V E K f)
    (od : Cond_order_d M D V D) (oe : Cond_order_d M E K E)
    (sd : Regular_d M D V A R z) (se : Regular_d M E K B S z)
    (ca : BooleanZF.Cba_d pairs A R z) (cb : BooleanZF.Cba_d pairs B S z) :
    ∃ F, Embedding_d pairs D f B S z A R F A ∧ M.IsSetBijectionFromTo pairs F B A := by
  obtain_dep ⟨F,Y,emb⟩ := cylinder_in_model Z D V E K f B S z A R
    od oe (iso_projection Z iso) se sd cb ca
  have eq := Z.1.eq_of_same_members Y A (fun W =>
    (emb.2.2.2.2.1 W).trans ⟨And.left,fun ha =>
      ⟨ha,fun x y t xt yt hx => (iso.1.1.2 x y t xt yt) ▸ hx⟩⟩)
  subst Y
  refine ⟨F,emb,⟨emb.1.function,emb.2.2.1⟩,?_⟩
  intro W hw
  obtain_dep ⟨U,uw⟩ := (emb.2.2.2.1 W).mp hw
  exact ⟨U,emb.1.function.input_mem_of_pairMember uw,uw⟩

/-- This equality holds even for arbitrary subsets of the small
condition order. In particular it holds for all regular open events. -/
theoremₛ composite_pull (left : Projection_d pairs D V E K f)
    (comp : Composite_d M f g h)
    (outer : Rpull_d D D f Y W) (inner : Rpull_d E E g X Y) :
    Rpull_d D D h X W := by
  intro c
  apply (outer c).trans
  refine ⟨?_,?_⟩
  · rintro ⟨cd,ne,d,cd',dy⟩
    obtain_dep ⟨_,_,i,di,ix⟩ := (inner d).mp dy
    exact ⟨cd,ne,i,(comp c i).mpr ⟨d,cd',di⟩,ix⟩
  rintro ⟨cd,ne,i,ci,ix⟩
  obtain_dep ⟨d,cd',di⟩ := (comp c i).mp ci
  have de := left.1.output_mem_of_pairMember cd'
  exact ⟨cd,ne,d,cd',(inner d).mpr ⟨de,proper Z de,i,di,ix⟩⟩

/-- Function graphs for a path in the diagram may be computed in
either order. The two arrows supplied at each step are complete. -/
theoremₛ compose_embeddings (left : Projection_d pairs D V E K f)
    (comp : Composite_d M f g h)
    (ef : Embedding_d pairs D f B T z A S F U)
    (eg : Embedding_d pairs E g C J z B T G L)
    (eh : Embedding_d pairs D h C J z A S I N) : Composite_d M G F I := by
  intro x y
  have via b (xb : ent x b G) (by' : ent b y F) : ent x y I :=
    (eh.2.1 x y).mpr ⟨eg.1.function.input_mem_of_pairMember xb,
      composite_pull Z left comp ((ef.2.1 b y).mp by').2 ((eg.2.1 x b).mp xb).2⟩
  refine ⟨?_,fun ⟨b,xb,by'⟩ => via b xb by'⟩
  intro xy
  obtain_dep ⟨b,hb,xb⟩ := eg.1.function.2.2 x (eh.1.function.input_mem_of_pairMember xy)
  obtain_dep ⟨a,_,ba⟩ := ef.1.function.2.2 b hb
  have xa := (eh.2.1 x a).mpr ⟨eg.1.function.input_mem_of_pairMember xb,
    composite_pull Z left comp ((ef.2.1 b a).mp ba).2 ((eg.2.1 x b).mp xb).2⟩
  exact ⟨b,xb,(eh.1.function.1.2 x a y xa xy) ▸ ba⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
