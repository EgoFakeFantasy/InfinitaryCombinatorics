import TraceClosed
import TraceContinuity

/-! Stationary reflection of new families in proper countable support iterations. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RowTrace

variable {ω w κ γ b δ α β F K D V L B R C G P A i j x y Y X H T q a p c k r E S n W J U I : M.Domain}

open YesMetaZFC.SetTheory.Ideal

/-- For every section the full restriction to the prefix reals
belongs to the prefix. A requested witness there can be found
whenever there was a terminal witness. -/
def Reflects (E N : Structure.{u}) (j : E.Domain → N.Domain) (w κ A Q : N.Domain) : Prop :=
  ∀ i, N.mem i κ → ∃ L, ∀ X,
    (E.mem X L ↔ N.MemberSubset (j X) w ∧ Entry_d N i (j X) A) ∧
    (N.MemberSubset (j X) w →
      (∃ Y, N.MemberSubset Y w ∧ Entry_d N i Y A ∧ Entry_d N (j X) Y Q) →
      ∃ Y, E.mem Y L ∧ Entry_d N (j X) (j Y) Q)

variable {U₀ : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U₀
local_alias "prior" => extension_l M zf B R B (fun p => M.mem p B ∧ U₀ p)

/-- Reflection for a family of arbitrary sets of reals, with one
prescribed binary relation on reals. The prefix bound and regularity
are measured in the final extension. For every club in that extension
there is a single suitable stage for all the sections. -/
theorem reflect_family (hw : M.IsOmega ω)
    (sys : Row_system_d pairs δ F K b) (supp : Row_system_supp_d pairs true ω F)
    (pr : ∀ a B R, Entry_d M a B F → Entry_d M a R K → Proper_d pairs ω B R B)
    (lim : BoundedLimit Z ω γ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U₀)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U₀ s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (nat : (later).IsOmega (e ω)) (wk : e ω ∈ e κ)
    (reg : (later).IsRegularCardinal (pairing ez) (e γ))
    (regκ : (later).IsRegularCardinal (pairing ez) (e κ)) (lt : e κ ∈ e γ)
    (cap : PrefixBound Z ez γ F K (e κ))
    {W' : (later).Domain} (cw : Oc_club_d (e γ) W') (A' Q' : (later).Domain) :
    ∃ α B R, M.mem α γ ∧ e α ∈ W' ∧ Tall_d (pairing ez) (e ω) (e α) ∧
      Entry_d M α B F ∧ Entry_d M α R K ∧
      ∃ j', PrefixMap Z B R D V U₀ j' ∧
        Reflects (extension_l M zf B R B (fun p => M.mem p B ∧ U₀ p)) (later) j' (e ω) (e κ) A' Q' := by
  obtain_dep ⟨C,G,T,approx,sections⟩ := approximate Z hw sys supp (pr γ D V hd hv)
    lim hd hv gen ez e chk full inj κ A'
  obtain_dep ⟨I,J,table⟩ := stage_formula Z sys lim.1.1 hd hv gen e chk full inj ω
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet (ZFC.models_zf_l ez) (e ω)
  have bounds := small_layers Z sys lim.1.1 hd hv gen ez e full nat power table cap
  obtain_dep ⟨a,aw,ag,tall,closed⟩ :=
    close_layers ez nat wk reg regκ lt cw power bounds approx Q'
  obtain ⟨α,ha,rfl⟩ := (full γ a).mp ag
  obtain_dep ⟨B,R,hb,hr⟩ := prefix_rows Z sys hd ha
  have link := sys.links α γ B R D V hb hr hd hv (lim.1.1.transitive.memberSubset ha)
  obtain_dep ⟨j',h⟩ := prefix_model Z (sys.stages α B R hb hr).order
    (sys.stages γ D V hd hv).order link gen
  have early := tall_pull Z ez e inj full (lim.1.1.mem ha) tall
  refine ⟨α,B,R,ha,aw,tall,hb,hr,j',h,?_⟩
  intro i hi
  obtain_dep ⟨L,law⟩ := sections α B R ha hb hr j' h i hi
  refine ⟨L,?_⟩
  intro X
  have answer (sub : (later).MemberSubset (j' X) (e ω)) :=
    closed i hi (j' X) sub (continuous Z hw sys supp (pr α B R hb hr) early hb hr h
      lim.1.1 ha e chk full table sub)
  constructor
  · constructor
    · intro hit
      exact (approx.1 i hi _).mpr ⟨e α,ag,(law _).mpr ((image_member_l j' h.injective h.full).mpr hit)⟩
    rintro ⟨sub,hit⟩
    exact (image_member_l j' h.injective h.full).mp ((law _).mp ((answer sub).1 hit))
  intro sub ask
  obtain_dep ⟨Y,mark,edge⟩ := (answer sub).2 ask
  obtain ⟨y,hy,rfl⟩ := (h.full L Y).mp ((law _).mp mark)
  exact ⟨y,hy,edge⟩

end RowTrace
end InfinitaryCombinatorics.CountableSupport
