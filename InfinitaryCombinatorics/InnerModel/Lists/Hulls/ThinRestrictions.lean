import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ThinBounds

/-! # A common bound for all restricted numberings

Carry out the three rudimentary operations in parallel over one small
set. No collection or admissibility of the level is assumed.
只做三步有界的层内运算，同时容纳各初段的限制图，不要求层满足收集。
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {γ α η θ τ ρ : M.Domain}

variable (oa : M.IsOrdinal a) (lx : Ja_value_d A a X) (cx : M.mem χ X)
  (hw : M.IsOmega w) (lim : M.IsLimitOrdinal χ)
include Z oa lx cx hw lim

theoremₛ small_restrictions (bx : M.mem b X) (ob : M.IsOrdinal b) (fx : M.mem f X)
    (inj : M.IsSetInjectionFromTo I f b χ) :
    ∃ R, M.mem R X ∧ ∀ x, M.mem x b → ∃ g, M.mem g R ∧ Co_inj0_d x χ g := by
  have start : Ra_small_d k χ X b := ⟨bx,f,fx,inj⟩
  haveₛ⟨E,smallE,be,fe⟩ := small_adjoin Z oa lx cx hw lim start fx
  haveₛ⟨D,smallD,ed,cd⟩ := small_adjoin Z oa lx cx hw lim smallE cx
  haveₛ⟨U,smallU,du,one⟩ := small_expand Z oa lx cx hw lim smallD
  haveₛ⟨V,smallV,uv,two⟩ := small_expand Z oa lx cx hw lim smallU
  haveₛ⟨R,smallR,_,three⟩ := small_expand Z oa lx cx hw lim smallV
  have fu := du f (ed f fe)
  have fv := uv f fu
  refine ⟨R,smallR.1,?_⟩
  intro x xb
  have xd := ed x (be x xb)
  haveₛ⟨P,prod⟩ := rd_fun_exists_l k .prod x χ x
  have pu := one P ⟨.prod,x,χ,x,xd,cd,xd,prod⟩
  haveₛ⟨Q,diff⟩ := rd_fun_exists_l k .diff f P f
  have qv := two Q ⟨.diff,f,P,f,fu,pu,fu,diff⟩
  haveₛ⟨g,gr⟩ := rd_fun_exists_l k .diff f Q f
  refine ⟨g,three g ⟨.diff,f,Q,f,fv,qv,fv,gr⟩,(co_inj0_iff_l k).mpr ?_⟩
  have sub p (pg : M.mem p g) := ((gr p).mp pg).1
  have entry s t : Rd_entry_d s t g ↔ M.mem s x ∧ M.mem t χ ∧ Rd_entry_d s t f := by
    constructor
    · rintro ⟨p,tag,pg⟩
      have pf := sub p pg
      have pp : M.mem p P := Classical.byContradiction fun np =>
        ((gr p).mp pg).2 ((diff p).mpr ⟨pf,np⟩)
      haveₛ⟨u,v,ux,vc,code⟩ := (prod p).mp pp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag code
      exact ⟨ux,vc,p,tag,pf⟩
    · rintro ⟨sx,tc,p,tag,pf⟩
      exact ⟨p,tag,(gr p).mpr ⟨pf,fun h => ((diff p).mp h).2 ((prod p).mpr ⟨s,t,sx,tc,tag⟩)⟩⟩
  have total s (sx : M.mem s x) : ∃ t, M.mem t χ ∧ Rd_entry_d s t g := by
    haveₛ⟨t,tc,st⟩ := inj.1.2.2 s (ob.transitive x xb s sx)
    exact ⟨t,tc,(entry s t).mpr ⟨sx,tc,st⟩⟩
  have rel : M.IsSetRelation I g := fun p hp => inj.1.1.1 p (sub p hp)
  have fn : M.IsSetFunction I g :=
    ⟨rel,fun s t u st su => inj.1.1.2 s t u ((entry s t).mp st).2.2 ((entry s u).mp su).2.2⟩
  exact ⟨⟨fn,(fun s => ⟨fun hs => (total s hs).imp fun _ h => h.2,
    fun ⟨t,st⟩ => ((entry s t).mp st).1⟩),total⟩,
    fun s t u su tu => inj.2 s t u ((entry s u).mp su).2.2 ((entry t u).mp tu).2.2⟩

theoremₛ small_first_injections (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L)
    (bx : M.mem b X) (ob : M.IsOrdinal b) (fx : M.mem f X)
    (inj : M.IsSetInjectionFromTo I f b χ) :
    ∃ D, Ra_small_d k χ X D ∧ ∀ y, M.mem y D ↔
      ∃ x, M.mem x b ∧ Rw_fiber_min_d (fun g v => Co_inj0_d v χ g) X L y x := by
  have start : Ra_small_d k χ X b := ⟨bx,f,fx,inj⟩
  haveₛ⟨S,sx,all⟩ := small_restrictions Z oa lx cx hw lim bx ob fx inj
  haveₛ⟨U,R,ux,rx,su,tr,well,seg⟩ := ja_order_window_l Z oa lx og ord sx
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ set! (x y χ) ⟪⌜co_inj0_m⌝ₚ(x,χ,y)⟫
    delta0 := deltaₛ co_inj0_delta_l .. }
  let e : Env M 1 := ⟨fun _ => χ,fun _ => X⟩
  apply start.first_l Z oa lx og ord cx ux rx well seg φ e (fun _ => cx)
  · exact fun _ _ _ _ => readₛ co_inj0_sat_l Z.1 ..
  · intro x xb
    haveₛ⟨g,gs,ig⟩ := all x xb
    exact ⟨g,tr S su g gs,ig⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
