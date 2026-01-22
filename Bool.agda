{-# OPTIONS --safe #-}
module Bool where

open import Base

private
  variable
    ℓ ℓ' : Level



trueᵒ : (◇ ⊩ true ∶ Boolᵒ {ℓ})
trueᵒ = id _

BoolᵒI : (b : Bool {ℓ}) → ◇ ⊩ b ∶ Boolᵒ
BoolᵒI false = id _
BoolᵒI true = id _

module basic {C : Boolᵒ {ℓ} ⇒ ltyp} {Δ₀ Δ₁ : sply ℓ} {x : C true ．} {y : C false ．} where
  BoolᵒE :
    (Δ₀ ⊩ x ∶ C true) → (Δ₁ ⊩ y ∶ C false)
    → (b : Bool)
    → (Δ₀ ^ ∣ b ∣ ⨾ Δ₁ ^ ∣ ¬ b ∣ ⊩ if_then_else_ {A = λ x₁ → C x₁ ．} b x y ∶ C b)
  BoolᵒE δ₀ δ₁ false = δ₁ ∘ (unitl _ ∘ id _ ⨾ᶠ unitr _)
  BoolᵒE δ₀ δ₁ true = δ₀ ∘ (unitr _ ∘ unitr _) 

-- module morecomplicated {C : Boolᵒ {ℓ} ⇒ ltyp} {Δ Δ₀ Δ₁ : sply ℓ} {x : C true ．} {y : C false ．} {b : Bool} where
--   BoolᵒE :
--     (Δ ⊩ b ∶ Boolᵒ)
--     → (Δ₀ ⊩ x ∶ C true)
--     → (Δ₁ ⊩ y ∶ C false)
--     → (Δ₀ ^ ∣ b ∣ ⨾ Δ₁ ^ ∣ ¬ b ∣ ⊩ if_then_else_ {A = λ x₁ → C x₁ ．} b x y ∶ C b)
--   BoolᵒE δ₀ δ₁ δ₂ = {!!} --  unitr _ ∘ basic.BoolᵒE {ℓ} {C} δ₀ δ₁ b ⨾ᶠ δ₂

module _ {C : Boolᵒ {ℓ} ⇒ ltyp} {Δ Δ₀ Δ₁ : sply ℓ} {x : C true ．} {y : C false ．} {b : Bool} where
  BoolᵒE :
    (◇ ⊩ b ∶ Boolᵒ)
    → (Δ₀ ⊩ x ∶ C true)
    → (Δ₁ ⊩ y ∶ C false)
    → (Δ₀ ^ ∣ b ∣ ⨾ Δ₁ ^ ∣ ¬ b ∣ ⊩ if_then_else_ {A = λ x₁ → C x₁ ．} b x y ∶ C b)
  BoolᵒE δ₀ δ₁ δ₂ = basic.BoolᵒE {ℓ} {C} δ₁ δ₂ b



