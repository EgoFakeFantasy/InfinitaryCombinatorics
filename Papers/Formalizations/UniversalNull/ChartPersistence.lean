import Formalizations.UniversalNull.ForestModuli

/-! Closure of continuous sample graphs commutes with taking a further
extension. In particular the graph on new branches is forced by the old
sample, independently of the intervening complete embeddings. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}

open RandomInput Guardrail.Prediction
variable {N : Structure.{u}} (Z' : N.Models ZFC) (e : M.Domain → N.Domain)
    (inj : Function.Injective e)
    (all : ∀ q v, N.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
variable {Ω : M.Domain → Prop} {S' P' f' x' y' u' v' : N.Domain}
    (gen : Generic_d M D V D Ω) (gs : ∀ v, N.mem v S' ↔ ∃ p, Ω p ∧ e p = v)
    (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (sys : System_d pairs w P X T R b D V)
    (bits : RowQuotient.Bits M w T R H K)
    (hk : M.mem k w) (py' : N.IsPowerSetOf P' (e w))
local_alias "edge" => image_entry_iff_l e inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l e inj all


include Z Z' inj all in
theoremₛ check_separates (sep : Separates_d M w f) : Separates_d N (e w) (e f) := by
  intro j hj
  obtain_dep ⟨n,hn,rfl⟩ := (all w j).mp hj
  obtain_dep ⟨m,hm,mod⟩ := sep n hn
  refine ⟨e m,(mem).mpr hm,?_⟩
  intro x y u v xy uv yv
  obtain_dep ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj all xy
  obtain_dep ⟨c,d,cd,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj all uv
  exact (old_agree e inj all).mpr (mod a b c d ab cd ((old_agree e inj all).mp yv))

include Z Z' inj all in
theoremₛ check_readout (read : Readout_d M w Q S H k x y) :
    Readout_d N (e w) (e Q) (e S) (e H) (e k) (e x) (e y) := by
  have votes (t i : M.Domain) : Vote_d N (e S) (e H) (e k) (e t) (e i) ↔
      Vote_d M S H k t i :=
    old_vote Z Z' e inj all (Ω := fun p => M.mem p S) (all S)
  intro j
  constructor
  · intro jy
    obtain_dep ⟨i,iy,rfl⟩ := (all y j).mp jy
    obtain_dep ⟨hi,m,hm,hit⟩ := (read i).mp iy
    refine ⟨(mem).mpr hi,e m,(mem).mpr hm,?_⟩
    intro a ha xa
    obtain_dep ⟨t,ht,rfl⟩ := (all Q a).mp ha
    exact (votes t i).mpr (hit t ht ((old_agree e inj all).mp xa))
  rintro ⟨hj,l,hl,hit⟩
  obtain_dep ⟨i,hi,rfl⟩ := (all w j).mp hj
  obtain_dep ⟨m,hm,rfl⟩ := (all w l).mp hl
  exact (mem).mpr ((read i).mpr ⟨hi,m,hm,fun t ht xt =>
    (votes t i).mp (hit (e t) ((mem).mpr ht) ((old_agree e inj all).mpr xt))⟩)

include hw py in
theoremₛ closure_by_dense (dense : DenseReals_d M w P Q)
    (ff : fn f Q Q) (gg : fn g P P) (uni : Uniform_d M w g)
    (agree : ∀ x y, ent x y f → ent x y g) : Extends_d M w P f g := by
  intro x y
  constructor
  · intro xy
    have hx := gg.input_mem_of_pairMember xy
    refine ⟨hx,gg.output_mem_of_pairMember xy,?_⟩
    intro m hm n hn
    obtain_dep ⟨l,hl,mod⟩ := uni n hn
    obtain_dep ⟨r,hr,mr,lr⟩ := join_nat Z hw hm hl
    obtain_dep ⟨u,hu,xu⟩ := dense.2 x hx r hr
    obtain_dep ⟨v,_,uv⟩ := ff.2.2 u hu
    exact ⟨u,v,uv,trim mr xu,mod x y u v xy (agree u v uv) (trim lr xu)⟩
  rintro ⟨hx,hy,cl⟩
  obtain_dep ⟨z,hz,xz⟩ := gg.2.2 x hx
  have eq : z = y := by
    apply all_bits Z hw py hz hy
    intro n hn
    obtain_dep ⟨m,hm,mod⟩ := uni n hn
    obtain_dep ⟨u,v,uv,xu,yv⟩ := cl m hm n hn
    exact link (mod x z u v xz (agree u v uv) xu) (flip yv)
  exact eq ▸ xz

include Z Z' inj all hw py py' in
theoremₛ reading_extends (ff : fn f P P) (reads : Reads_d M w Q S H k f)
    (gg : N.IsSetFunctionFromTo (pairing Z') f' P' P')
    (reads' : Reads_d N (e w) (e Q) (e S) (e H) (e k) f')
    (uni : Uniform_d N (e w) f') : Extends_d N (e w) P' (e f) f' := by
  have law := checked_law Z Z' e inj all hw py
  have dense := (law.2 P' py').1
  apply closure_by_dense Z' law.1 py' dense (image_function_l e inj all ff) gg uni
  intro u v uv
  obtain_dep ⟨x,y,xy,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj all uv
  obtain_dep ⟨a,_,xa⟩ := gg.2.2 (e x) (dense.1 _ ((mem).mpr (ff.input_mem_of_pairMember xy)))
  have r := check_readout Z Z' e inj all (reads x y xy)
  have eq : a = e y := Z'.1.eq_of_same_members _ _ fun i =>
    (reads' (e x) a xa i).trans (r i).symm
  exact eq ▸ xa

include Z Z' inj all hw py py' in
theoremₛ persistent_chart (ff : fn f P P) (uni : Uniform_d M w f) (sep : Separates_d M w f) :
    ∃ g, N.IsSetFunctionFromTo (pairing Z') g P' P' ∧ Extends_d N (e w) P' (e f) g ∧
      Uniform_d N (e w) g ∧ Separates_d N (e w) g ∧ Chart_d (pairing Z') (e w) P' P' g := by
  have law := checked_law Z Z' e inj all hw py
  obtain_dep ⟨g,gg,ext,ug⟩ := extend_map Z' law.1 py' (law.2 P' py').1
    (image_function_l e inj all ff) (check_uniform Z Z' e inj all uni)
  have sg := separates_extension (check_separates Z Z' e inj all sep) ext
  exact ⟨g,gg,ext,ug,sg,separating_chart Z' law.1 py' gg ug sg⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
