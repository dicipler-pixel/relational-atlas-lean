"""Pack plotted RGB images using an indexed palette. Text and formulae remain vector objects.
Usage: python3 controls/pdf_images.py typeset.pdf PAPER.pdf
"""
import sys,fitz,zlib
from PIL import Image
p=fitz.open(sys.argv[1])
for page in p:
    for x,alpha,w,h,b,kind,*_ in page.get_images():
        if not alpha:continue
        rgba=fitz.Pixmap(p,alpha)
        assert min(rgba.samples)==255
        raw=fitz.Pixmap(p,x)
        assert raw.n==3
        quant=Image.frombytes("RGB",(w,h),raw.samples).quantize(colors=128,method=Image.Quantize.MEDIANCUT,dither=Image.Dither.NONE)
        lut=bytes(quant.getpalette())
        p.xref_set_key(x,'SMask','null')
        p.xref_set_key(x,'ColorSpace','[/Indexed /DeviceRGB '+str(len(lut)//3-1)+' <'+lut.hex()+'>]')
        p.xref_set_key(x,'DecodeParms','null')
        p.update_stream(x,zlib.compress(quant.tobytes(),9),compress=False)
        p.xref_set_key(x,'Filter','/FlateDecode')
p.save(sys.argv[2],garbage=3,no_new_id=True)
