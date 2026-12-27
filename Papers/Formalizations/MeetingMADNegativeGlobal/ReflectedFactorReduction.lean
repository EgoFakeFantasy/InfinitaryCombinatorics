import Formalizations.MeetingMADNegativeGlobal.FactorReceipts
import Formalizations.MeetingMADNegativeGlobal.NativeLaverMenus

/-! Stage-to-terminal composition of actual generic receipts. The
remaining local receipt is precisely the actual old-actor and menu
certificate in the immediate factor extension. -/
namespace Formalizations.MeetingMADNegativeGlobal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open Formalizations.MeetingMADNegativeInner

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf
variable {α B R b Aname Tname tname C S D V : M.Domain} {U : M.Domain → Prop}
local_alias "earlier" => extension_l M zf B R B (fun p => M.mem p B ∧ U p)
local_alias "later" => extension_l M zf D V D U

theorem reflected_factor_reduction
    (O : Cond_order_d M B R B) (L : Cond_order_d M C S C)
    (last : Cond_order_d M D V D) (lastGen : Generic_d M D V D U)
    (link : Row_link_d pairs α B R C S) (step : Row_next_d M α B R b Aname Tname tname C S)
    (pre : Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M Aname Tname) b)
    {j k} (h : PrefixMap Z B R D V U j) (g : PrefixMap Z C S D V U k)
    (hb : M.mem b B ∧ U b)
    {Q J : (earlier).Domain}
    (va : Qval_d M B R B (fun p => M.mem p B ∧ U p) Aname Q)
    (vt : Qval_d M B R B (fun p => M.mem p B ∧ U p) Tname J)
    (factorOrder : Cond_order_d (earlier) Q J Q)
    {w K W h₀ X₀ : M.Domain}
    (hw : M.IsOmega w)
    (grid : DyadicGrid_d pairs w K W)
    (bh : Narrow.Budget_d pairs w h₀) (dh : DyadicBudget_d pairs w h₀)
    (family : Narrow.Tests_d pairs w X₀)
    (f₀ : M.Domain → (earlier).Domain)
    (chk₀ : ∀ a s, Check_d M b a s → Qval_d M B R B (fun p => M.mem p B ∧ U p) s (f₀ a))
    (nat₀ : (earlier).IsOmega (f₀ w))
    (ZN : (later).Models ZFC)
    (e₀ : M.Domain → (later).Domain)
    (chkN : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e₀ a))
    (natN : (later).IsOmega (e₀ w))
    (captured : Narrow.Captured_d (pairing ZN) (e₀ w) (e₀ X₀))
    {Aold : (earlier).Domain} {A : (later).Domain}
    (mad : MadFamily_d (pairing ZN) (e₀ w) A)
    (oldSub : (later).MemberSubset (j Aold) A)
    (receipt : ∀ (G : (earlier).Domain → Prop) (gen : Generic_d (earlier) Q J Q G),
      let I := extension_l (earlier) (ZFC.models_zf_l h.zfc) Q J Q G
      ∀ (ZI : I.Models ZFC) (b₁ : (earlier).Domain), G b₁ →
        ∀ (a₁ : (earlier).Domain → I.Domain),
          (∀ x s, Check_d (earlier) b₁ x s → Qval_d (earlier) Q J Q G s (a₁ x)) →
          Function.Injective a₁ →
          (∀ x y, I.mem y (a₁ x) ↔ ∃ z, (earlier).mem z x ∧ a₁ z=y) →
          I.IsOmega (a₁ (f₀ w)) →
          ∃ F : I.Domain, I.IsSetFunctionFromTo (pairing ZI) F (a₁ (f₀ W)) (a₁ (f₀ w)) ∧
            DyadicRowInjective_d I F ∧
            (∀ x, I.mem x (a₁ Aold) → ∃ Y, PacketPreimage_d I F (a₁ (f₀ W)) x Y ∧
              DyadicSmall_d (pairing ZI) (a₁ (f₀ w)) (a₁ (f₀ K)) (a₁ (f₀ W)) Y) ∧
            ∀ S₀, PacketMenus.Menu_d pairs w K h₀ S₀ →
                MenuPoison_d (pairing ZI) (a₁ (f₀ w)) (a₁ (f₀ h₀)) (a₁ Aold) F (a₁ (f₀ S₀))) :
    ∃ F, DyadicReduction_d (pairing ZN) (e₀ w) (e₀ K) (e₀ W) A F := by
  obtain_dep ⟨f,checks,full,inj⟩ := check_map_l O zf h.generic hb
  have same x : f x=f₀ x := by
    obtain_dep ⟨s,hs,_,_⟩ := zf_check_l M zf hb.1 x
    exact qval_unique_l (checks x s hs) (chk₀ x s hs)
  have f₀i : Function.Injective f₀ := by
    intro x y eq
    exact inj ((same x).trans (eq.trans (same y).symm))
  have f₀f : ∀ x y, (earlier).mem y (f₀ x) ↔ ∃ z, M.mem z x ∧ f₀ z=y := by
    intro x y
    have read : (earlier).mem y (f x) ↔ ∃ z, M.mem z x ∧ f z=y := full x y
    rw [← same x]
    exact read.trans (exists_congr (fun z => and_congr_right (fun _ => by rw [same z])))
  have jcomm x : j (f₀ x)=e₀ x := by
    obtain_dep ⟨s,hs,_,_⟩ := zf_check_l M zf hb.1 x
    exact qval_unique_l (h.names (f₀ x) s (chk₀ x s hs)) (chkN x s hs)
  obtain ⟨H,hH,gen,v,vi,vf,comm,ground,gv,accepted,_,_⟩ :=
    factor_extension_into_final Z O L last lastGen link step pre h g va vt factorOrder
  let I := extension_l (earlier) (ZFC.models_zf_l h.zfc) Q J Q (fun q => (later).mem (j q) H)
  let ZI := preserves_zfc_l factorOrder h.zfc gen
  obtain ⟨b₁,hb₁⟩ := gen.inhabited
  obtain_dep ⟨a₁,chk₁,af₁,ai₁⟩ := check_map_l factorOrder (ZFC.models_zf_l h.zfc) gen hb₁
  have acond x : v (a₁ x)=j x := comm x (a₁ x)
    ((gval_check_map_l factorOrder (ZFC.models_zf_l h.zfc) gen hb₁ a₁ chk₁ x (a₁ x)).mpr rfl)
  have acomm x : v (a₁ (f₀ x))=e₀ x := (acond (f₀ x)).trans (jcomm x)
  have wi : I.IsOmega (a₁ (f₀ w)) := image_omega_l (hEN := ZI.1) a₁ ai₁ af₁
    (ZFC.models_zf_l h.zfc) (internal_foundation_l factorOrder (ZFC.models_zf_l h.zfc) gen) nat₀
    (fun T => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ZI)) T (a₁ (f₀ w)))
  obtain_dep ⟨F,ff,ri,old,poison⟩ := receipt _ gen ZI b₁ hb₁ a₁ chk₁ ai₁ af₁ wi
  let a : M.Domain → I.Domain := a₁ ∘ f₀
  have ai : Function.Injective a := ai₁.comp f₀i
  have af : ∀ x y, I.mem y (a x) ↔ ∃ z, M.mem z x ∧ a z=y := by
    intro x y
    constructor
    · intro hy
      obtain ⟨p,hp,rfl⟩ := (af₁ (f₀ x) y).mp hy
      obtain ⟨z,hz,rfl⟩ := (f₀f x p).mp hp
      exact ⟨z,hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact (af₁ (f₀ x) (a₁ (f₀ z))).mpr ⟨f₀ z,(f₀f x (f₀ z)).mpr ⟨z,hz,rfl⟩,rfl⟩
  have natN' : (later).IsOmega (v (a w)) := (acomm w).symm ▸ natN
  have captured' : Narrow.Captured_d (pairing ZN) (v (a w)) (v (a X₀)) := by
    rw [show v (a w)=e₀ w from acomm w,show v (a X₀)=e₀ X₀ from acomm X₀]
    exact captured
  have mad' : MadFamily_d (pairing ZN) (v (a w)) A := (acomm w).symm ▸ mad
  have sub' : (later).MemberSubset (v (a₁ Aold)) A := (acond Aold).symm ▸ oldSub
  have final := fixed_reduction_via_factor_receipts Z ZI ZN a v ai af vi vf hw wi natN'
    grid bh dh family captured' ff ri mad' sub' old poison
  refine ⟨v F,?_⟩
  rw [show e₀ w=v (a w) from (acomm w).symm,show e₀ K=v (a K) from (acomm K).symm,
    show e₀ W=v (a W) from (acomm W).symm]
  exact final

#print axioms reflected_factor_reduction
end Formalizations.MeetingMADNegativeGlobal
