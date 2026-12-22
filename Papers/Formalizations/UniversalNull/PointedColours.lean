import Formalizations.UniversalNull.PetalChain
import Formalizations.UniversalNull.RowReservoir

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
variable (prep : Prepared pairs w a B R D S)
    (sk : Ground.Level_d pairs a k) (sc : Ground.Level_d pairs k c)
variable (cat : Catalogue pairs a k c B D F L U)

include prep cat in
theoremₛ fibre_size (hd : M.mem d D) : card d a := by
  obtainₛ f,ff,law := ⟪p ∈ d ↦ r ∈ a | entry_sat_l(p,r,F)⟫ using pairs
  case total => exact fun p hp => (cat.serial.2.2 p (prep.sys.inside _ hd _ hp).1).imp fun _ h => h.2
  case unique => exact fun p _ => cat.serial.1.2 p
  case bound => exact fun _ _ _ h => cat.serial.output_mem_of_pairMember h
  exact ⟨f,ff,fun p q r pr qr => cat.distinct _ hd _ _ _ (ff.input_mem_of_pairMember pr)
    (ff.input_mem_of_pairMember qr) ((law _ _).mp pr).2 ((law _ _).mp qr).2⟩

include prep sk cat in
theoremₛ pointed_colours :
    ∃ W E J, pow W c ∧ fn E B W ∧ fn J B k ∧ (∀ p X, ent p X E → card X a) ∧
      ∀ p q X Y j, ent p X E → ent q Y E → ent p j J → ent q j J →
        ∃ s t b r, M.mem s D ∧ M.mem t D ∧ M.mem p s ∧ M.mem q t ∧
          ent s X U ∧ ent t Y U ∧ ent s b L ∧ ent t b L ∧ ent p r F ∧ ent q r F := by
  let ρ := Definable.nilEnv B
  let φ : BinarySchema 0 := {code := closedₛ (Definitional.Formula.mem (.bound 1) .newest)}
  have eq p s : φ.denote ρ p s ↔ M.mem p s := Iff.rfl
  obtain_dep ⟨f,ff,owner⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := B) (Y := D) (by
    intro p hp
    obtain_dep ⟨s,hs,ps⟩ := prep.sys.located p hp (fun h => KP.mem_irrefl_d kp B (h ▸ hp))
    exact ⟨s,hs,(eq _ _).mpr ps⟩)
  obtain_dep ⟨W,pw,fu⟩ := cat.supports
  obtainₛ E,fe,rule := ⟪U ∘ f⟫ via ff, fu
  have ak := inc Z (sk.1.1.1.transitive.memberSubset sk.1.2.1)
  have ik : M.IsInfiniteCardinal pairs w k := ⟨sk.1.1,CantorMass.trans Z prep.inf.2 ak⟩
  obtainₛ T,pt := ⟪k × a⟫ using pairs
  obtain_dep ⟨g,fg⟩ := ZF.infinite_product_l pairs zf prep.omega ik (CantorMass.refl Z k) ak pt
  obtainₛ h,fh,read := ⟪p ∈ B ↦ x ∈ T | ∃ s b r, entry_sat_l(p,s,f) ∧
    entry_sat_l(s,b,L) ∧ entry_sat_l(p,r,F) ∧ kpair_sat_l(x,b,r)⟫ using pairs
  case total =>
    intro p hp
    obtain_dep ⟨s,hs,ps⟩ := ff.2.2 p hp
    obtain_dep ⟨b,_,sb⟩ := cat.label.2.2 _ hs
    obtain_dep ⟨r,_,pr⟩ := cat.serial.2.2 _ hp
    obtain_dep ⟨x,br⟩ := (pairs).total b r
    exact ⟨x,s,b,r,ps,sb,pr,br⟩
  case unique =>
    rintro p _ x y ⟨s,b,r,ps,sb,pr,br⟩ ⟨t,d,l,pt',td,pl,dl⟩
    obtain rfl := ff.1.2 _ _ _ ps pt'
    obtain rfl := cat.label.1.2 _ _ _ sb td
    obtain rfl := cat.serial.1.2 _ _ _ pr pl
    exact (pairs).unique br dl
  case bound =>
    rintro p x _ ⟨s,b,r,_,sb,pr,br⟩
    exact (pt _).mpr ⟨b,cat.label.output_mem_of_pairMember sb,r,cat.serial.output_mem_of_pairMember pr,br⟩
  obtainₛ J,fj,col := ⟪g ∘ h⟫ via fh, fg.1
  refine ⟨W,E,J,pw,fe,fj,?_,?_⟩
  · intro p X px
    obtain_dep ⟨_,s,_,sx⟩ := (rule _ _).mp px
    exact cat.small _ _ sx
  intro p q X Y j px qy pj qj
  obtain_dep ⟨_,x,hx,xj⟩ := (col _ _).mp pj
  obtain_dep ⟨_,y,hy,yj⟩ := (col _ _).mp qj
  obtain rfl := fg.2 _ _ _ xj yj
  obtain_dep ⟨_,s,b,r,ps,sb,pr,br⟩ := (read _ _).mp hx
  obtain_dep ⟨_,t,d,l,qt,td,ql,dl⟩ := (read _ _).mp hy
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M br dl
  obtain_dep ⟨_,s',ps',sx⟩ := (rule _ _).mp px
  obtain_dep ⟨_,t',qt',ty⟩ := (rule _ _).mp qy
  obtain rfl := ff.1.2 _ _ _ ps ps'
  obtain rfl := ff.1.2 _ _ _ qt qt'
  exact ⟨s,t,b,r,ff.output_mem_of_pairMember ps,ff.output_mem_of_pairMember qt,
    (eq _ _).mp (owner _ _ ps),(eq _ _).mp (owner _ _ qt),sx,ty,sb,td,pr,ql⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
